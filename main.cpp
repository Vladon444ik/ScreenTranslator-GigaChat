#define NOMINMAX
#define UNICODE
#define _UNICODE
#include <windows.h>
#include <windowsx.h>
#include <winhttp.h>
#include <shellapi.h>

#define WM_TRAYICON (WM_APP + 1)
#define WM_FINISH_SELECTION (WM_APP + 2)
#define WM_PIPELINE_DONE (WM_APP + 3)

#define ID_TRAY_EXIT 1001
#define IDT_TRAY_RETRY 1
#define IDT_SELECTION_GUARD 2

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

using namespace std;

// Сколько ждём tesseract и сколько раз пробуем вернуть иконку в трей
const DWORD kTesseractTimeoutMs = 60000;
const int kTrayRetryMax = 10;
const UINT kTrayRetryIntervalMs = 3000;
// Игра в Borderless может заново вернуть свой 3x3-захват курсора — на время
// выделения периодически снимаем его
const UINT kSelectionGuardIntervalMs = 25;
const size_t kMaxRequestBytes = 480;
const size_t kMaxResponseBytes = 1024 * 1024;

// GigaChat: OAuth остаётся на старом хосте, модельный API уже на api.giga.chat
const wchar_t* kGigaChatAuthHost = L"ngw.devices.sberbank.ru";
const WORD kGigaChatAuthPort = 9443;
const wchar_t* kGigaChatApiHost = L"api.giga.chat";
const DWORD kGigaChatTokenRefreshMs = 60 * 1000;
const DWORD kGigaChatRequestTimeoutMs = 60000;

// Разбор TSV и раскладка перевода по абзацам
const int kOcrMinWordConfidence = 40;
const int kMinFontSize = 8;
const int kGlobalScaleMin = 80;
const int kParagraphScaleMin = 70;
const int kParagraphGap = 3;
const int kMinExpandGap = 8;
const int kLayoutMargin = 4;
const size_t kGigaChatChunkBytes = 5000;
const size_t kMyMemoryMaxParagraphs = 20;

// Построчные подложки перевода: полупрозрачные, с небольшим скруглением
const int kPlateAlpha = 191;  // 0.75
const int kPlatePadX = 4;
const int kPlatePadY = 2;
const int kPlateRadius = 3;
const int kPlateGap = 2;
// Мелкий текст: одна общая плашка на весь блок, а не на каждую строку
const int kSmallTextMergeFontSize = 20;

HHOOK mouseHook = nullptr;
HHOOK keyboardHook = nullptr;
HWND overlay = nullptr;
HWND translationWindow = nullptr;

wstring translationText;

NOTIFYICONDATAW trayIconData{};
HICON trayIconHandle = nullptr;
bool trayIconAdded = false;
int trayRetryCount = 0;

bool selecting = false;
bool dragging = false;
bool busy = false;
// Alt нажали во время нашего выделения — его отпускание тоже глушим,
// чтобы игра не увидела «висящий» Alt
bool altKeySwallowed = false;

// Квадрат захвата курсора игры на время выделения: пока наш оверлей показан
// без активации, игра остаётся foreground и не сворачивается
RECT selectionSavedClip{};
bool selectionSavedClipValid = false;

// Поток конвейера: нужен, чтобы дождаться его при выходе из программы
HANDLE pipelineThread = nullptr;

int screenLeft = 0;
int screenTop = 0;
int screenWidth = 0;
int screenHeight = 0;

POINT startPoint{};
POINT currentPoint{};

// Абсолютные пути: рабочая папка exe, tesseract и временные файлы
wstring appDirectory;
wstring tesseractPath;
wstring workDirectory;
wstring selectionBmpPath;
wstring ocrResultBasePath;
wstring ocrResultPath;

UINT taskbarCreatedMessage = 0;

// Кэш подобранного шрифта для окна перевода (старый режим, один блок)
HFONT cachedFont = nullptr;
wstring cachedFontText;
int cachedFontWidth = 0;
int cachedFontHeight = 0;

// Шрифты блоков по кеглю: создаём один раз на размер, чистим при уничтожении окна
vector<pair<int, HFONT>> blockFontCache;

// Слово из TSV tesseract: координаты относительно снимка области
struct OcrWord {
  string text;
  int block = 0;
  int paragraph = 0;
  int line = 0;
  int index = 0;
  int left = 0;
  int top = 0;
  int width = 0;
  int height = 0;
  float confidence = 0.0f;
};

// Строка: слова одной строки, объединённые в один прямоугольник
struct OcrLine {
  int block = 0;
  int paragraph = 0;
  int line = 0;
  int left = 0;
  int top = 0;
  int right = 0;
  int bottom = 0;
  // Ширина первого слова: нужна, чтобы понять, влезло бы оно в остаток
  // предыдущей строки или перенос был осознанным (новый абзац)
  int firstWordWidth = 0;
  string text;

  int Width() const { return right - left; }

  int Height() const { return bottom - top; }
};

// Абзац — единица перевода и вёрстки: строки, склеенные по смыслу
struct OcrParagraph {
  int id = 0;
  int lineCount = 0;
  int lineHeight = 0;
  // Шаг сетки строк оригинала: расстояние между top соседних строк
  int pitch = 0;
  int baseFontSize = 0;
  int left = 0;
  int top = 0;
  int right = 0;
  int bottom = 0;
  // Верх каждой исходной строки: перевод ставится на эти же уровни
  vector<int> lineTops;
  string source;
  wstring translation;

  int Width() const { return right - left; }

  int Height() const { return bottom - top; }
};

// Готовый блок для отрисовки: перевод абзаца и его прямоугольник
struct TranslationBlock {
  wstring text;
  // Перевод, разбитый на строки; каждая рисуется на своём уровне
  vector<wstring> lines;
  vector<int> lineTops;
  int left = 0;
  int top = 0;
  int right = 0;
  int bottom = 0;
  int fontSize = 0;
  // Палитра абзаца: подложка и текст подбираются по оригиналу
  COLORREF plateColor = RGB(32, 32, 32);
  COLORREF textColor = RGB(255, 255, 255);
};

// Снимок выделения в памяти: нужен, чтобы подобрать цвета по оригиналу.
// Пиксели BGRA, строки сверху вниз.
struct SelectionImage {
  int width = 0;
  int height = 0;
  vector<unsigned char> pixels;

  bool Empty() const { return width <= 0 || height <= 0 || pixels.empty(); }
};

struct PipelineResult {
  bool ok = false;
  string text;
  vector<TranslationBlock> blocks;
  wstring error;
  int x = 0;
  int y = 0;
  int width = 0;
  int height = 0;
};

// Блоки текущего результата; принадлежат UI-потоку
vector<TranslationBlock> translationBlocks;

struct SelectionJob {
  int x = 0;
  int y = 0;
  int width = 0;
  int height = 0;
};

// Настройки из %APPDATA%\ScreenTranslator\config.ini
// Без ключа GigaChat программа работает через MyMemory, как раньше
struct AppConfig {
  bool useGigaChat = false;
  bool fallbackToMyMemory = true;
  wstring authorizationKey;
  wstring model = L"GigaChat-2";
  wstring scope = L"GIGACHAT_API_PERS";
  wstring configPath;
};

AppConfig appConfig;

// Токен GigaChat живёт 30 минут; обновляем его заранее, в одном потоке
wstring gigachatAccessToken;
ULONGLONG gigachatTokenDeadline = 0;

void BeginSelection();
void ShowTrayBalloon(const wstring& title, const wstring& text);

wstring GetApplicationDirectory() {
  wchar_t path[MAX_PATH]{};

  DWORD length = GetModuleFileNameW(nullptr, path, MAX_PATH);

  if (length == 0 || length >= MAX_PATH) {
    return L".\\";
  }

  wstring result(path);

  size_t pos = result.find_last_of(L"\\/");

  if (pos != wstring::npos) {
    result.resize(pos + 1);
  }

  return result;
}

wstring PathJoin(const wstring& directory, const wstring& name) {
  if (directory.empty()) {
    return name;
  }

  wchar_t last = directory.back();

  if (last == L'\\' || last == L'/') {
    return directory + name;
  }

  return directory + L"\\" + name;
}

bool FileExists(const wstring& path) {
  DWORD attributes = GetFileAttributesW(path.c_str());

  return attributes != INVALID_FILE_ATTRIBUTES &&
         (attributes & FILE_ATTRIBUTE_DIRECTORY) == 0;
}

wstring GetTempDirectory() {
  wchar_t buffer[MAX_PATH]{};

  DWORD length = GetTempPathW(MAX_PATH, buffer);

  if (length == 0) {
    return L".";
  }

  return wstring(buffer, length);
}

wstring ResolveTesseractPath() {
  // 1) рядом с exe, 2) стандартная установка, 3) PATH
  wstring local = PathJoin(appDirectory, L"tesseract.exe");

  if (FileExists(local)) {
    return local;
  }

  wstring standard = L"C:\\Program Files\\Tesseract-OCR\\tesseract.exe";

  if (FileExists(standard)) {
    return standard;
  }

  wchar_t found[MAX_PATH]{};

  if (SearchPathW(nullptr, L"tesseract.exe", nullptr, MAX_PATH, found,
                  nullptr) > 0) {
    return wstring(found);
  }

  return L"";
}

void UpdateScreenMetrics() {
  screenLeft = GetSystemMetrics(SM_XVIRTUALSCREEN);
  screenTop = GetSystemMetrics(SM_YVIRTUALSCREEN);
  screenWidth = GetSystemMetrics(SM_CXVIRTUALSCREEN);
  screenHeight = GetSystemMetrics(SM_CYVIRTUALSCREEN);
}

void InitializePaths() {
  appDirectory = GetApplicationDirectory();
  workDirectory = GetTempDirectory();

  selectionBmpPath = PathJoin(workDirectory, L"ScreenTranslator_selection.bmp");
  ocrResultBasePath = PathJoin(workDirectory, L"ScreenTranslator_ocr_result");
  ocrResultPath = ocrResultBasePath + L".tsv";

  tesseractPath = ResolveTesseractPath();
}

// Дожидаемся, чтобы композитор убрал скрытый оверлей до снимка экрана
void FlushComposition() {
  typedef HRESULT(WINAPI * DwmFlushProc)();

  static HMODULE dwmModule = LoadLibraryW(L"dwmapi.dll");

  static DwmFlushProc dwmFlush =
      dwmModule
          ? reinterpret_cast<DwmFlushProc>(
                reinterpret_cast<void*>(GetProcAddress(dwmModule, "DwmFlush")))
          : nullptr;

  if (dwmFlush) {
    dwmFlush();
    dwmFlush();
  } else {
    Sleep(30);
  }
}

string TrimSpaces(const string& text) {
  size_t start = 0;

  size_t end = text.size();

  while (start < end &&
         (text[start] == ' ' || text[start] == '\t' || text[start] == '\r' ||
          text[start] == '\n')) {
    ++start;
  }

  while (end > start &&
         (text[end - 1] == ' ' || text[end - 1] == '\t' ||
          text[end - 1] == '\r' || text[end - 1] == '\n')) {
    --end;
  }

  return text.substr(start, end - start);
}

wstring TrimWide(const wstring& text) {
  size_t start = 0;

  size_t end = text.size();

  while (start < end && (text[start] == L' ' || text[start] == L'\t' ||
                         text[start] == L'\r' || text[start] == L'\n')) {
    ++start;
  }

  while (end > start && (text[end - 1] == L' ' || text[end - 1] == L'\t' ||
                         text[end - 1] == L'\r' || text[end - 1] == L'\n')) {
    --end;
  }

  return text.substr(start, end - start);
}

// Обрезаем UTF-8 по границе символа, по возможности по границе слова
string TruncateUtf8(const string& text, size_t maxBytes) {
  if (text.size() <= maxBytes) {
    return text;
  }

  size_t cut = maxBytes;

  while (cut > 0 &&
         (static_cast<unsigned char>(text[cut]) & 0xC0) == 0x80) {
    --cut;
  }

  string result = text.substr(0, cut);

  size_t space = result.find_last_of(" \t\r\n");

  if (space != string::npos && space > result.size() / 2) {
    result.resize(space);
  }

  return result;
}

void AppendUtf8(string& output, unsigned int code) {
  if (code == 0) {
    return;
  }

  if (code <= 0x7F) {
    output += static_cast<char>(code);
  } else if (code <= 0x7FF) {
    output += static_cast<char>(0xC0 | (code >> 6));
    output += static_cast<char>(0x80 | (code & 0x3F));
  } else if (code <= 0xFFFF) {
    output += static_cast<char>(0xE0 | (code >> 12));
    output += static_cast<char>(0x80 | ((code >> 6) & 0x3F));
    output += static_cast<char>(0x80 | (code & 0x3F));
  } else {
    output += static_cast<char>(0xF0 | (code >> 18));
    output += static_cast<char>(0x80 | ((code >> 12) & 0x3F));
    output += static_cast<char>(0x80 | ((code >> 6) & 0x3F));
    output += static_cast<char>(0x80 | (code & 0x3F));
  }
}

bool ParseHex4(const string& text, size_t position, unsigned int& value) {
  if (position + 4 > text.size()) {
    return false;
  }

  value = 0;

  for (size_t i = position; i < position + 4; ++i) {
    char c = text[i];

    unsigned int digit = 0;

    if (c >= '0' && c <= '9') {
      digit = static_cast<unsigned int>(c - '0');
    } else if (c >= 'a' && c <= 'f') {
      digit = static_cast<unsigned int>(c - 'a' + 10);
    } else if (c >= 'A' && c <= 'F') {
      digit = static_cast<unsigned int>(c - 'A' + 10);
    } else {
      return false;
    }

    value = (value << 4) | digit;
  }

  return true;
}

// Разбор JSON-экранирования, включая \" \\ \/ \b \f и surrogate pairs
string DecodeJsonEscapes(const string& input) {
  string output;

  output.reserve(input.size());

  for (size_t i = 0; i < input.size(); ++i) {
    char c = input[i];

    if (c != '\\' || i + 1 >= input.size()) {
      output += c;

      continue;
    }

    char next = input[i + 1];

    if (next == '"') {
      output += '"';

      ++i;
    } else if (next == '\\') {
      output += '\\';

      ++i;
    } else if (next == '/') {
      output += '/';

      ++i;
    } else if (next == 'b') {
      output += '\b';

      ++i;
    } else if (next == 'f') {
      output += '\f';

      ++i;
    } else if (next == 'n') {
      output += '\n';

      ++i;
    } else if (next == 'r') {
      output += '\r';

      ++i;
    } else if (next == 't') {
      output += '\t';

      ++i;
    } else if (next == 'u') {
      unsigned int code = 0;

      if (!ParseHex4(input, i + 2, code)) {
        output += c;

        continue;
      }

      i += 5;

      // Суррогатная пара: \uD83D\uDE00 -> один символ
      if (code >= 0xD800 && code <= 0xDBFF && i + 6 < input.size() &&
          input[i + 1] == '\\' && input[i + 2] == 'u') {
        unsigned int low = 0;

        if (ParseHex4(input, i + 3, low) && low >= 0xDC00 && low <= 0xDFFF) {
          unsigned int combined =
              0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);

          i += 6;

          AppendUtf8(output, combined);

          continue;
        }
      }

      AppendUtf8(output, code);
    } else {
      output += c;
    }
  }

  return output;
}

// Значение translatedText: ищем закрывающую кавычку с учётом \" внутри
bool ParseTranslatedText(const string& response, string& outText) {
  const string marker = "\"translatedText\":\"";

  size_t start = response.find(marker);

  if (start == string::npos) {
    return false;
  }

  start += marker.size();

  size_t end = start;

  while (end < response.size()) {
    char c = response[end];

    if (c == '\\') {
      end += 2;

      continue;
    }

    if (c == '"') {
      break;
    }

    ++end;
  }

  if (end >= response.size()) {
    return false;
  }

  outText = DecodeJsonEscapes(response.substr(start, end - start));

  return true;
}

// Позиция значения после "key": в JSON
bool FindJsonValuePosition(const string& json, size_t searchFrom,
                           const string& key, size_t& valuePos) {
  string marker = "\"" + key + "\"";

  size_t pos = json.find(marker, searchFrom);

  if (pos == string::npos) {
    return false;
  }

  pos += marker.size();

  while (pos < json.size() && isspace(static_cast<unsigned char>(json[pos]))) {
    ++pos;
  }

  if (pos >= json.size() || json[pos] != ':') {
    return false;
  }

  ++pos;

  while (pos < json.size() && isspace(static_cast<unsigned char>(json[pos]))) {
    ++pos;
  }

  valuePos = pos;

  return true;
}

// Строка JSON, начиная с открывающей кавычки; позиция после закрывающей
bool ParseJsonStringAt(const string& json, size_t quotePos, string& value,
                       size_t& endPos) {
  if (quotePos >= json.size() || json[quotePos] != '"') {
    return false;
  }

  size_t end = quotePos + 1;

  while (end < json.size()) {
    char c = json[end];

    if (c == '\\') {
      end += 2;

      continue;
    }

    if (c == '"') {
      break;
    }

    ++end;
  }

  if (end >= json.size()) {
    return false;
  }

  value = DecodeJsonEscapes(json.substr(quotePos + 1, end - quotePos - 1));

  endPos = end + 1;

  return true;
}

bool FindJsonString(const string& json, const string& key, string& value) {
  size_t pos = 0;

  if (!FindJsonValuePosition(json, 0, key, pos)) {
    return false;
  }

  size_t end = 0;

  return ParseJsonStringAt(json, pos, value, end);
}

bool ParseJsonIntAt(const string& json, size_t pos, long long& value) {
  bool negative = false;

  if (pos < json.size() && json[pos] == '-') {
    negative = true;

    ++pos;
  }

  size_t start = pos;

  long long result = 0;

  while (pos < json.size() && json[pos] >= '0' && json[pos] <= '9') {
    result = result * 10 + (json[pos] - '0');

    ++pos;
  }

  if (pos == start) {
    return false;
  }

  value = negative ? -result : result;

  return true;
}

bool FindJsonInt(const string& json, const string& key, long long& value) {
  size_t pos = 0;

  if (!FindJsonValuePosition(json, 0, key, pos)) {
    return false;
  }

  return ParseJsonIntAt(json, pos, value);
}

string EscapeJsonString(const string& input) {
  string output;

  output.reserve(input.size() + 16);

  const char hex[] = "0123456789abcdef";

  for (unsigned char c : input) {
    if (c == '"') {
      output += "\\\"";
    } else if (c == '\\') {
      output += "\\\\";
    } else if (c == '\b') {
      output += "\\b";
    } else if (c == '\f') {
      output += "\\f";
    } else if (c == '\n') {
      output += "\\n";
    } else if (c == '\r') {
      output += "\\r";
    } else if (c == '\t') {
      output += "\\t";
    } else if (c < 0x20) {
      output += "\\u00";
      output += hex[c >> 4];
      output += hex[c & 0x0F];
    } else {
      output += static_cast<char>(c);
    }
  }

  return output;
}

// MyMemory при лимитах кладёт служебный текст в translatedText
bool IsServiceMessage(const string& text) {
  string upper;

  upper.reserve(text.size());

  for (char c : text) {
    upper += (c >= 'a' && c <= 'z') ? static_cast<char>(c - 32) : c;
  }

  if (upper.find("MYMEMORY WARNING") != string::npos) return true;
  if (upper.find("QUERY LENGTH LIMIT EXCEEDED") != string::npos) return true;
  if (upper.find("INVALID SOURCE LANGUAGE") != string::npos) return true;
  if (upper.find("PLEASE SELECT TWO DISTINCT LANGUAGES") != string::npos) return true;

  return false;
}

bool SaveSelectionAsBmp(int x, int y, int width, int height,
                        SelectionImage& image, wstring& error) {
  error.clear();

  image.width = 0;
  image.height = 0;
  image.pixels.clear();

  if (width <= 0 || height <= 0) {
    error = L"Некорректный размер области";

    return false;
  }

  // Размер считаем в 64 битах: на нескольких 4K-мониторах int переполняется
  unsigned long long imageSize64 =
      static_cast<unsigned long long>(width) *
      static_cast<unsigned long long>(height) * 4ULL;

  if (imageSize64 > 0x7FFFFFFFULL ||
      imageSize64 + 54ULL > 0xFFFFFFFFULL) {
    error = L"Область слишком большая для снимка";

    return false;
  }

  const int imageSize = static_cast<int>(imageSize64);

  HDC screenDC = GetDC(nullptr);

  HDC memoryDC = CreateCompatibleDC(screenDC);

  HBITMAP bitmap = CreateCompatibleBitmap(screenDC, width, height);

  if (!screenDC || !memoryDC || !bitmap) {
    if (bitmap) {
      DeleteObject(bitmap);
    }

    if (memoryDC) {
      DeleteDC(memoryDC);
    }

    if (screenDC) {
      ReleaseDC(nullptr, screenDC);
    }

    error = L"Не удалось создать снимок области";

    return false;
  }

  HGDIOBJ oldBitmap = SelectObject(memoryDC, bitmap);

  bool copied = BitBlt(memoryDC, 0, 0, width, height, screenDC, x, y, SRCCOPY);

  SelectObject(memoryDC, oldBitmap);

  BITMAPINFO info{};

  info.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
  info.bmiHeader.biWidth = width;
  info.bmiHeader.biHeight = height;
  info.bmiHeader.biPlanes = 1;
  info.bmiHeader.biBitCount = 32;
  info.bmiHeader.biCompression = BI_RGB;
  info.bmiHeader.biSizeImage = static_cast<DWORD>(imageSize);

  bool saved = false;

  vector<unsigned char> pixels;

  try {
    pixels.resize(static_cast<size_t>(imageSize));
  } catch (...) {
    DeleteObject(bitmap);
    DeleteDC(memoryDC);
    ReleaseDC(nullptr, screenDC);

    error = L"Не хватает памяти для снимка";

    return false;
  }

  int lines = 0;

  if (copied) {
    lines = GetDIBits(memoryDC, bitmap, 0, height, pixels.data(), &info,
                      DIB_RGB_COLORS);
  }

  if (copied && lines == height) {
    BITMAPFILEHEADER fileHeader{};

    fileHeader.bfType = 0x4D42;
    fileHeader.bfOffBits = sizeof(BITMAPFILEHEADER) + sizeof(BITMAPINFOHEADER);
    fileHeader.bfSize = fileHeader.bfOffBits + static_cast<DWORD>(imageSize);

    ofstream file(filesystem::path(selectionBmpPath), ios::binary);

    if (file) {
      file.write(reinterpret_cast<const char*>(&fileHeader), sizeof(fileHeader));

      file.write(reinterpret_cast<const char*>(&info.bmiHeader),
                 sizeof(info.bmiHeader));

      file.write(reinterpret_cast<const char*>(pixels.data()), imageSize);

      saved = file.good();
    }

    if (!saved) {
      error = L"Не удалось записать снимок области";
    }
  } else {
    error = L"Не удалось прочитать пиксели области";
  }

  // Пиксели нужны и после OCR: по ним подбираются цвета плашек.
  // GetDIBits отдаёт строки снизу вверх — переворачиваем на месте.
  if (saved) {
    try {
      image.pixels = std::move(pixels);

      vector<unsigned char> row(static_cast<size_t>(width) * 4);

      for (int rowIndex = 0; rowIndex < height / 2; ++rowIndex) {
        unsigned char* top =
            image.pixels.data() + static_cast<size_t>(rowIndex) * width * 4;

        unsigned char* bottom = image.pixels.data() +
                                static_cast<size_t>(height - 1 - rowIndex) *
                                    width * 4;

        memcpy(row.data(), top, static_cast<size_t>(width) * 4);
        memcpy(top, bottom, static_cast<size_t>(width) * 4);
        memcpy(bottom, row.data(), static_cast<size_t>(width) * 4);
      }

      image.width = width;
      image.height = height;
    } catch (...) {
      // Цвета не подобрались — это не повод терять распознанный текст
      image.width = 0;
      image.height = 0;
      image.pixels.clear();
    }
  }

  DeleteObject(bitmap);
  DeleteDC(memoryDC);
  ReleaseDC(nullptr, screenDC);

  return saved;
}

wstring Utf8ToWide(const string& text) {
  if (text.empty()) {
    return L"";
  }

  int size = MultiByteToWideChar(CP_UTF8, 0, text.c_str(), -1, nullptr, 0);

  if (size <= 0) {
    return L"";
  }

  wstring result(size, L'\0');

  MultiByteToWideChar(CP_UTF8, 0, text.c_str(), -1, result.data(), size);

  // Последний символ — терминатор, в строку он не входит
  result.resize(size - 1);

  return result;
}

string WideToUtf8(const wstring& text) {
  if (text.empty()) {
    return "";
  }

  int size = WideCharToMultiByte(CP_UTF8, 0, text.c_str(), -1, nullptr, 0,
                                 nullptr, nullptr);

  if (size <= 0) {
    return "";
  }

  string result(size, '\0');

  WideCharToMultiByte(CP_UTF8, 0, text.c_str(), -1, result.data(), size,
                      nullptr, nullptr);

  // Последний байт — терминатор, в строку он не входит
  result.resize(size - 1);

  return result;
}

// Выделение идёт без активации нашего оверлея: игра остаётся foreground.
// На это время снимаем захват курсора (в Borderless SDL зажимает его в 3x3),
// сохраняя исходный квадрат, чтобы вернуть его после выделения.
void SaveAndReleaseClipCursorForSelection() {
  RECT clip{};

  if (!selectionSavedClipValid && GetClipCursor(&clip)) {
    selectionSavedClip = clip;
    selectionSavedClipValid = true;
  }

  ClipCursor(nullptr);
}

void RestoreClipCursorAfterSelection() {
  if (!selectionSavedClipValid) {
    return;
  }

  RECT saved = selectionSavedClip;

  selectionSavedClipValid = false;

  ClipCursor(&saved);
}

wstring GetAppDataDirectory() {
  wchar_t buffer[MAX_PATH]{};

  DWORD length = GetEnvironmentVariableW(L"APPDATA", buffer, MAX_PATH);

  if (length == 0 || length >= MAX_PATH) {
    return L"";
  }

  return wstring(buffer, length);
}

wstring GetConfigPath() {
  wstring appData = GetAppDataDirectory();

  if (appData.empty()) {
    return L"";
  }

  return PathJoin(PathJoin(appData, L"ScreenTranslator"), L"config.ini");
}

wstring ReadConfigValue(const wstring& path, const wchar_t* key,
                        const wstring& fallback) {
  if (path.empty()) {
    return fallback;
  }

  wchar_t buffer[4096]{};

  DWORD length = GetPrivateProfileStringW(L"gigachat", key, L"", buffer, 4096,
                                          path.c_str());

  if (length == 0) {
    return fallback;
  }

  return TrimWide(wstring(buffer, length));
}

// Создаём шаблон конфига при первом запуске, чтобы ключ было куда вписать
void EnsureConfigTemplate() {
  wstring path = GetConfigPath();

  if (path.empty() || FileExists(path)) {
    return;
  }

  wstring directory = PathJoin(GetAppDataDirectory(), L"ScreenTranslator");

  error_code ec;

  filesystem::create_directories(filesystem::path(directory), ec);

  ofstream file(filesystem::path(path), ios::binary);

  if (!file) {
    return;
  }

  file << "; ScreenTranslator — настройки перевода\r\n"
       << "; Впишите Authorization Key из GigaChat Studio в authorization_key.\r\n"
       << "; Без ключа используется MyMemory. enabled=0 — принудительно MyMemory.\r\n"
       << "; fallback=1 — при ошибке GigaChat пробовать MyMemory.\r\n"
       << "\r\n"
       << "[gigachat]\r\n"
       << "enabled=1\r\n"
       << "fallback=1\r\n"
       << "authorization_key=\r\n"
       << "model=GigaChat-2\r\n"
       << "scope=GIGACHAT_API_PERS\r\n";
}

void LoadConfig() {
  EnsureConfigTemplate();

  appConfig.configPath = GetConfigPath();

  wstring enabled = ReadConfigValue(appConfig.configPath, L"enabled", L"1");
  wstring fallback = ReadConfigValue(appConfig.configPath, L"fallback", L"1");
  wstring key = ReadConfigValue(appConfig.configPath, L"authorization_key", L"");
  wstring model = ReadConfigValue(appConfig.configPath, L"model", L"GigaChat-2");
  wstring scope = ReadConfigValue(appConfig.configPath, L"scope", L"GIGACHAT_API_PERS");

  // Запасной способ: ключ можно передать переменной окружения
  if (key.empty()) {
    wchar_t buffer[4096]{};

    DWORD length =
        GetEnvironmentVariableW(L"GIGACHAT_AUTHORIZATION_KEY", buffer, 4096);

    if (length > 0 && length < 4096) {
      key = TrimWide(wstring(buffer, length));
    }
  }

  // Ключ часто копируют с переносами строк — убираем все пробелы
  wstring sanitizedKey;

  for (wchar_t c : key) {
    if (c != L' ' && c != L'\t' && c != L'\r' && c != L'\n') {
      sanitizedKey += c;
    }
  }

  key = sanitizedKey;

  bool enabledFlag =
      !(enabled == L"0" || enabled == L"false" || enabled == L"False");

  bool fallbackFlag =
      !(fallback == L"0" || fallback == L"false" || fallback == L"False");

  appConfig.authorizationKey = key;
  appConfig.useGigaChat = enabledFlag && !key.empty();
  appConfig.fallbackToMyMemory = fallbackFlag;

  if (!model.empty()) {
    appConfig.model = model;
  }

  if (!scope.empty()) {
    appConfig.scope = scope;
  }
}

bool TranslateTextMyMemory(const string& text, string& translated,
                           wstring& error) {
  translated.clear();

  error.clear();

  string prepared = TruncateUtf8(TrimSpaces(text), kMaxRequestBytes);

  if (prepared.empty()) {
    error = L"Нечего переводить";

    return false;
  }

  string encoded;

  const char hex[] = "0123456789ABCDEF";

  for (unsigned char c : prepared) {
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
        (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '.' ||
        c == '~') {
      encoded += static_cast<char>(c);
    } else {
      encoded += '%';
      encoded += hex[c >> 4];
      encoded += hex[c & 0x0F];
    }
  }

  HINTERNET session =
      WinHttpOpen(L"ScreenTranslator/1.0", WINHTTP_ACCESS_TYPE_DEFAULT_PROXY,
                  WINHTTP_NO_PROXY_NAME, WINHTTP_NO_PROXY_BYPASS, 0);

  if (!session) {
    error = L"Не удалось открыть HTTP-сессию";

    return false;
  }

  // Без таймаутов зависшее соединение подвешивает поток на десятки секунд
  WinHttpSetTimeouts(session, 5000, 5000, 10000, 10000);

  HINTERNET connection = WinHttpConnect(
      session, L"api.mymemory.translated.net", INTERNET_DEFAULT_HTTPS_PORT, 0);

  if (!connection) {
    WinHttpCloseHandle(session);

    error = L"Не удалось подключиться к переводчику";

    return false;
  }

  wstring path = L"/get?q=";

  for (char c : encoded) {
    path += static_cast<wchar_t>(c);
  }

  path += L"&langpair=en%7Cru";

  HINTERNET request =
      WinHttpOpenRequest(connection, L"GET", path.c_str(), nullptr,
                         WINHTTP_NO_REFERER, WINHTTP_DEFAULT_ACCEPT_TYPES,
                         WINHTTP_FLAG_SECURE);

  bool requestOk = false;

  DWORD statusCode = 0;

  string response;

  if (request &&
      WinHttpSendRequest(request, WINHTTP_NO_ADDITIONAL_HEADERS, 0,
                         WINHTTP_NO_REQUEST_DATA, 0, 0, 0) &&
      WinHttpReceiveResponse(request, nullptr)) {
    DWORD statusSize = sizeof(statusCode);

    if (WinHttpQueryHeaders(request,
                            WINHTTP_QUERY_STATUS_CODE |
                                WINHTTP_QUERY_FLAG_NUMBER,
                            WINHTTP_HEADER_NAME_BY_INDEX, &statusCode,
                            &statusSize, WINHTTP_NO_HEADER_INDEX)) {
      requestOk = true;

      char buffer[4096];

      DWORD bytesRead = 0;

      while (WinHttpReadData(request, buffer, sizeof(buffer), &bytesRead) &&
             bytesRead > 0) {
        if (response.size() + bytesRead > kMaxResponseBytes) {
          break;
        }

        response.append(buffer, bytesRead);
      }
    }
  }

  if (request) {
    WinHttpCloseHandle(request);
  }

  WinHttpCloseHandle(connection);
  WinHttpCloseHandle(session);

  if (!requestOk) {
    error = L"Переводчик не ответил";

    return false;
  }

  if (statusCode != 200) {
    error = L"Переводчик ответил ошибкой HTTP " + to_wstring(statusCode);

    return false;
  }

  string parsed;

  if (!ParseTranslatedText(response, parsed)) {
    error = L"Не удалось разобрать ответ переводчика";

    return false;
  }

  parsed = TrimSpaces(parsed);

  if (parsed.empty()) {
    error = L"Переводчик вернул пустой ответ";

    return false;
  }

  if (IsServiceMessage(parsed)) {
    error = L"Лимит MyMemory исчерпан, попробуйте позже или сократите текст";

    return false;
  }

  translated = parsed;

  return true;
}

// GigaChat: просим только перевод и строгий JSON, чтобы привязать строки по id
const wchar_t* kGigaChatSystemPrompt =
    L"Ты — профессиональный переводчик. Переводи текст с английского на русский. "
    L"Верни только перевод, без пояснений, комментариев и транслитерации в скобках. "
    L"Сохраняй имена, числа, URL, e-mail, горячие клавиши и плейсхолдеры как в оригинале. "
    L"Если текст уже на русском, верни его без изменений. "
    L"Ответ строго в формате JSON: {\"items\":[{\"id\":0,\"ru\":\"перевод\"}]}.";

const char* kGigaChatResponseSchema =
    "{\"type\":\"object\",\"properties\":{\"items\":{\"type\":\"array\","
    "\"items\":{\"type\":\"object\",\"properties\":{"
    "\"id\":{\"type\":\"integer\"},\"ru\":{\"type\":\"string\"}},"
    "\"required\":[\"id\",\"ru\"],\"additionalProperties\":false}}},"
    "\"required\":[\"items\"],\"additionalProperties\":false}";

wstring NewGuidString() {
  GUID guid{};

  if (CoCreateGuid(&guid) != S_OK) {
    // Практически не случается; запасной вариант — время и счётчик
    ULONGLONG ticks = GetTickCount64();

    wchar_t fallback[64]{};

    swprintf(fallback, 64, L"%08llx-0000-4000-8000-%012llx",
             static_cast<unsigned long long>(ticks & 0xFFFFFFFFULL),
             static_cast<unsigned long long>((ticks * 2654435761ULL) &
                                             0xFFFFFFFFFFFFULL));

    return wstring(fallback);
  }

  wchar_t buffer[40]{};

  if (StringFromGUID2(guid, buffer, 40) <= 0) {
    return L"00000000-0000-4000-8000-000000000000";
  }

  wstring result(buffer);

  // StringFromGUID2 возвращает {XXXXXXXX-...}; RqUID нужен без скобок
  if (result.size() >= 2 && result.front() == L'{' && result.back() == L'}') {
    result = result.substr(1, result.size() - 2);
  }

  return result;
}

ULONGLONG NowUnixMilliseconds() {
  FILETIME fileTime{};

  GetSystemTimeAsFileTime(&fileTime);

  ULARGE_INTEGER value{};

  value.LowPart = fileTime.dwLowDateTime;
  value.HighPart = fileTime.dwHighDateTime;

  // 100-нс интервалы с 1601 года → миллисекунды с 1970 года
  return (value.QuadPart - 116444736000000000ULL) / 10000ULL;
}

wstring DescribeWinHttpFailure(const wchar_t* stage) {
  DWORD code = GetLastError();

  wstring message = wstring(stage) + L" (код " + to_wstring(code) + L")";

  if (code == ERROR_WINHTTP_SECURE_FAILURE) {
    message += L". Установите сертификат Минцифры (см. GUIDE)";
  } else if (code == ERROR_WINHTTP_TIMEOUT) {
    message += L". Превышено время ожидания";
  } else if (code == ERROR_WINHTTP_NAME_NOT_RESOLVED ||
             code == ERROR_WINHTTP_CANNOT_CONNECT) {
    message += L". Проверьте интернет и доступ к api.giga.chat";
  }

  return message;
}

void ReadHttpResponseBody(HINTERNET request, string& response) {
  char buffer[8192];

  DWORD bytesRead = 0;

  while (WinHttpReadData(request, buffer, sizeof(buffer), &bytesRead) &&
         bytesRead > 0) {
    if (response.size() + bytesRead > kMaxResponseBytes) {
      break;
    }

    response.append(buffer, bytesRead);
  }
}

// OAuth GigaChat: ключ меняется на access_token на 30 минут
bool RequestGigaChatToken(string& token, long long& expiresAtMs,
                          wstring& error) {
  token.clear();

  expiresAtMs = 0;

  error.clear();

  HINTERNET session = WinHttpOpen(
      L"ScreenTranslator/1.0", WINHTTP_ACCESS_TYPE_DEFAULT_PROXY,
      WINHTTP_NO_PROXY_NAME, WINHTTP_NO_PROXY_BYPASS, 0);

  if (!session) {
    error = L"Не удалось открыть HTTP-сессию GigaChat";

    return false;
  }

  WinHttpSetTimeouts(session, 10000, 10000, 15000, 20000);

  HINTERNET connection =
      WinHttpConnect(session, kGigaChatAuthHost, kGigaChatAuthPort, 0);

  if (!connection) {
    WinHttpCloseHandle(session);

    error = L"Не удалось подключиться к серверу авторизации GigaChat";

    return false;
  }

  HINTERNET request = WinHttpOpenRequest(
      connection, L"POST", L"/api/v2/oauth", nullptr, WINHTTP_NO_REFERER,
      WINHTTP_DEFAULT_ACCEPT_TYPES, WINHTTP_FLAG_SECURE);

  if (!request) {
    WinHttpCloseHandle(connection);
    WinHttpCloseHandle(session);

    error = L"Не удалось создать запрос авторизации GigaChat";

    return false;
  }

  // Сервер Сбера запрашивает клиентский сертификат в TLS; без явного отказа
  // WinHTTP завершает запрос ошибкой 12044 (CLIENT_AUTH_CERT_NEEDED)
  if (!WinHttpSetOption(request, WINHTTP_OPTION_CLIENT_CERT_CONTEXT, nullptr,
                        0)) {
    WinHttpCloseHandle(request);
    WinHttpCloseHandle(connection);
    WinHttpCloseHandle(session);

    error = L"Не удалось отключить клиентский сертификат для GigaChat";

    return false;
  }

  wstring headers = L"Authorization: Basic " + appConfig.authorizationKey +
                    L"\r\nRqUID: " + NewGuidString() +
                    L"\r\nContent-Type: application/x-www-form-urlencoded"
                    L"\r\nAccept: application/json";

  string body = "scope=" + WideToUtf8(appConfig.scope);

  DWORD statusCode = 0;

  string response;

  bool sent =
      WinHttpSendRequest(request, headers.c_str(), static_cast<DWORD>(-1),
                         body.data(), static_cast<DWORD>(body.size()),
                         static_cast<DWORD>(body.size()), 0) != FALSE &&
      WinHttpReceiveResponse(request, nullptr) != FALSE;

  if (sent) {
    DWORD statusSize = sizeof(statusCode);

    if (WinHttpQueryHeaders(request,
                            WINHTTP_QUERY_STATUS_CODE |
                                WINHTTP_QUERY_FLAG_NUMBER,
                            WINHTTP_HEADER_NAME_BY_INDEX, &statusCode,
                            &statusSize, WINHTTP_NO_HEADER_INDEX)) {
      ReadHttpResponseBody(request, response);
    } else {
      sent = false;
    }
  }

  wstring failure =
      sent ? L"" : DescribeWinHttpFailure(L"GigaChat: нет связи");

  WinHttpCloseHandle(request);
  WinHttpCloseHandle(connection);
  WinHttpCloseHandle(session);

  if (!sent) {
    error = failure;

    return false;
  }

  if (statusCode != 200) {
    error = L"GigaChat: ключ не принят (HTTP " + to_wstring(statusCode) + L")";

    return false;
  }

  string accessToken;

  if (!FindJsonString(response, "access_token", accessToken) ||
      accessToken.empty()) {
    error = L"GigaChat: OAuth не вернул токен";

    return false;
  }

  FindJsonInt(response, "expires_at", expiresAtMs);

  token = accessToken;

  return true;
}

bool EnsureGigaChatToken(wstring& error) {
  error.clear();

  if (!gigachatAccessToken.empty() &&
      GetTickCount64() < gigachatTokenDeadline) {
    return true;
  }

  string token;

  long long expiresAtMs = 0;

  if (!RequestGigaChatToken(token, expiresAtMs, error)) {
    gigachatAccessToken.clear();

    gigachatTokenDeadline = 0;

    return false;
  }

  gigachatAccessToken = Utf8ToWide(token);

  // expires_at — миллисекунды Unix; переводим в монотонное время
  ULONGLONG lifetime = 25ULL * 60ULL * 1000ULL;

  if (expiresAtMs > 0) {
    ULONGLONG nowMs = NowUnixMilliseconds();

    if (static_cast<ULONGLONG>(expiresAtMs) > nowMs) {
      lifetime = static_cast<ULONGLONG>(expiresAtMs) - nowMs;
    }
  }

  if (lifetime > kGigaChatTokenRefreshMs) {
    lifetime -= kGigaChatTokenRefreshMs;
  } else {
    lifetime /= 2;
  }

  gigachatTokenDeadline = GetTickCount64() + lifetime;

  return true;
}

// Разбор content: {"items":[{"id":0,"ru":"..."}]}
bool ParseGigaChatItems(const string& content,
                        vector<pair<int, string>>& items) {
  items.clear();

  size_t pos = 0;

  while (true) {
    size_t idPos = 0;

    if (!FindJsonValuePosition(content, pos, "id", idPos)) {
      break;
    }

    long long id = 0;

    if (!ParseJsonIntAt(content, idPos, id)) {
      return false;
    }

    size_t textPos = 0;

    if (!FindJsonValuePosition(content, idPos, "ru", textPos)) {
      return false;
    }

    string text;

    size_t endPos = 0;

    if (!ParseJsonStringAt(content, textPos, text, endPos)) {
      return false;
    }

    items.push_back(make_pair(static_cast<int>(id), text));

    pos = endPos;
  }

  return !items.empty();
}

string BuildGigaChatRequestBody(const wchar_t* prompt,
                                const string& userContent) {
  string body =
      "{\"model\":\"" + EscapeJsonString(WideToUtf8(appConfig.model)) + "\",";

  body += "\"temperature\":0.1,";
  body += "\"max_tokens\":4096,";
  body += "\"stream\":false,";
  body += "\"messages\":[";
  body += "{\"role\":\"system\",\"content\":\"" +
          EscapeJsonString(WideToUtf8(prompt)) + "\"},";
  body += "{\"role\":\"user\",\"content\":\"" + EscapeJsonString(userContent) +
          "\"}";
  body += "],\"response_format\":{\"type\":\"json_schema\",\"schema\":";
  body += kGigaChatResponseSchema;
  body += ",\"strict\":true}}";

  return body;
}

bool SendGigaChatChatRequest(const wchar_t* prompt, const string& userContent,
                             string& response, DWORD& statusCode,
                             wstring& error) {
  response.clear();

  statusCode = 0;

  error.clear();

  HINTERNET session = WinHttpOpen(
      L"ScreenTranslator/1.0", WINHTTP_ACCESS_TYPE_DEFAULT_PROXY,
      WINHTTP_NO_PROXY_NAME, WINHTTP_NO_PROXY_BYPASS, 0);

  if (!session) {
    error = L"Не удалось открыть HTTP-сессию GigaChat";

    return false;
  }

  WinHttpSetTimeouts(session, 10000, 10000, 30000, kGigaChatRequestTimeoutMs);

  HINTERNET connection =
      WinHttpConnect(session, kGigaChatApiHost, INTERNET_DEFAULT_HTTPS_PORT, 0);

  if (!connection) {
    WinHttpCloseHandle(session);

    error = L"Не удалось подключиться к api.giga.chat";

    return false;
  }

  HINTERNET request = WinHttpOpenRequest(
      connection, L"POST", L"/v1/chat/completions", nullptr,
      WINHTTP_NO_REFERER, WINHTTP_DEFAULT_ACCEPT_TYPES, WINHTTP_FLAG_SECURE);

  if (!request) {
    WinHttpCloseHandle(connection);
    WinHttpCloseHandle(session);

    error = L"Не удалось создать запрос перевода GigaChat";

    return false;
  }

  // На всякий случай повторяем отказ от клиентского сертификата
  WinHttpSetOption(request, WINHTTP_OPTION_CLIENT_CERT_CONTEXT, nullptr, 0);

  wstring headers = L"Authorization: Bearer " + gigachatAccessToken +
                    L"\r\nContent-Type: application/json"
                    L"\r\nAccept: application/json";

  string body = BuildGigaChatRequestBody(prompt, userContent);

  bool sent =
      WinHttpSendRequest(request, headers.c_str(), static_cast<DWORD>(-1),
                         body.data(), static_cast<DWORD>(body.size()),
                         static_cast<DWORD>(body.size()), 0) != FALSE &&
      WinHttpReceiveResponse(request, nullptr) != FALSE;

  if (sent) {
    DWORD statusSize = sizeof(statusCode);

    if (WinHttpQueryHeaders(request,
                            WINHTTP_QUERY_STATUS_CODE |
                                WINHTTP_QUERY_FLAG_NUMBER,
                            WINHTTP_HEADER_NAME_BY_INDEX, &statusCode,
                            &statusSize, WINHTTP_NO_HEADER_INDEX)) {
      ReadHttpResponseBody(request, response);
    } else {
      sent = false;
    }
  }

  wstring failure =
      sent ? L"" : DescribeWinHttpFailure(L"GigaChat: нет связи");

  WinHttpCloseHandle(request);
  WinHttpCloseHandle(connection);
  WinHttpCloseHandle(session);

  if (!sent) {
    error = failure;

    return false;
  }

  return true;
}

wstring DescribeGigaChatHttpError(DWORD statusCode) {
  switch (statusCode) {
    case 400:
      return L"GigaChat: неверный запрос, проверьте ключ и scope";
    case 401:
      return L"GigaChat: неверный или просроченный токен";
    case 402:
      return L"GigaChat: исчерпан бесплатный лимит токенов";
    case 403:
      return L"GigaChat: нет доступа, проверьте проект и ключ";
    case 413:
      return L"GigaChat: текст слишком длинный для модели";
    case 422:
      return L"GigaChat: модель отклонила запрос (формат или модель)";
    case 429:
      return L"GigaChat: превышен лимит запросов, попробуйте позже";
    case 500:
      return L"GigaChat: внутренняя ошибка сервиса";
    default:
      return L"GigaChat ответил ошибкой HTTP " + to_wstring(statusCode);
  }
}

bool TranslateTextGigaChat(const string& text, string& translated,
                           wstring& error) {
  translated.clear();

  error.clear();

  string prepared = TrimSpaces(text);

  if (prepared.empty()) {
    error = L"Нечего переводить";

    return false;
  }

  if (!EnsureGigaChatToken(error)) {
    return false;
  }

  for (int attempt = 0; attempt < 2; ++attempt) {
    DWORD statusCode = 0;

    string response;

    if (!SendGigaChatChatRequest(kGigaChatSystemPrompt, prepared, response,
                                 statusCode, error)) {
      return false;
    }

    // Токен мог истечь между запросами — обновляем и повторяем один раз
    if (statusCode == 401 && attempt == 0) {
      gigachatAccessToken.clear();

      gigachatTokenDeadline = 0;

      if (!EnsureGigaChatToken(error)) {
        return false;
      }

      continue;
    }

    if (statusCode != 200) {
      error = DescribeGigaChatHttpError(statusCode);

      return false;
    }

    string finishReason;

    FindJsonString(response, "finish_reason", finishReason);

    if (finishReason == "blacklist") {
      error = L"GigaChat отклонил текст из-за фильтра содержимого";

      return false;
    }

    if (finishReason == "length") {
      error = L"GigaChat обрезал перевод: выделите область поменьше";

      return false;
    }

    string content;

    if (!FindJsonString(response, "content", content)) {
      error = L"GigaChat вернул ответ без перевода";

      return false;
    }

    vector<pair<int, string>> items;

    if (!ParseGigaChatItems(content, items)) {
      error = L"Не удалось разобрать JSON-ответ GigaChat";

      return false;
    }

    string result;

    for (const auto& item : items) {
      if (item.first == 0) {
        result = item.second;

        break;
      }
    }

    if (result.empty()) {
      result = items.front().second;
    }

    result = TrimSpaces(result);

    if (result.empty()) {
      error = L"GigaChat вернул пустой перевод";

      return false;
    }

    translated = result;

    return true;
  }

  error = L"GigaChat: не удалось обновить токен";

  return false;
}

// Основной вход: GigaChat, при ошибке — MyMemory
bool TranslateText(const string& text, string& translated, wstring& error) {
  translated.clear();

  error.clear();

  if (!appConfig.useGigaChat) {
    return TranslateTextMyMemory(text, translated, error);
  }

  wstring gigaError;

  if (TranslateTextGigaChat(text, translated, gigaError)) {
    return true;
  }

  if (!appConfig.fallbackToMyMemory) {
    error = gigaError;

    return false;
  }

  wstring fallbackError;

  if (TranslateTextMyMemory(text, translated, fallbackError)) {
    return true;
  }

  error = gigaError;

  if (error.empty()) {
    error = L"Не удалось перевести текст";
  }

  return false;
}

bool ParseIntField(const string& field, int& value) {
  size_t position = 0;

  bool negative = false;

  if (position < field.size() && field[position] == '-') {
    negative = true;

    ++position;
  }

  size_t start = position;

  long long result = 0;

  while (position < field.size() && field[position] >= '0' &&
         field[position] <= '9') {
    // Координаты экрана заведомо меньше миллиона: защита от переполнения
    if (position - start >= 7) {
      return false;
    }

    result = result * 10 + (field[position] - '0');

    ++position;
  }

  // Поле должно быть целиком числом: хвост вроде "12x" — признак мусора
  if (position == start || position != field.size()) {
    return false;
  }

  value = static_cast<int>(negative ? -result : result);

  return true;
}

bool ParseFloatField(const string& field, float& value) {
  if (field.empty()) {
    return false;
  }

  const char* text = field.c_str();

  char* end = nullptr;

  double parsed = strtod(text, &end);

  // NaN/inf и хвост вроде "95.5abc" — признак мусора в TSV
  if (end == text || *end != '\0' || !isfinite(parsed)) {
    return false;
  }

  value = static_cast<float>(parsed);

  return true;
}

// Первые maxFields-1 полей режем по табам, последнее забирает остаток строки:
// в столбце text может встретиться что угодно, кроме разве что табов
vector<string> SplitTsvFields(const string& row, size_t maxFields) {
  vector<string> fields;

  size_t start = 0;

  while (fields.size() + 1 < maxFields) {
    size_t tab = row.find('\t', start);

    if (tab == string::npos) {
      break;
    }

    fields.push_back(row.substr(start, tab - start));

    start = tab + 1;
  }

  fields.push_back(row.substr(start));

  return fields;
}

bool HasLetterOrDigit(const string& text) {
  for (unsigned char c : text) {
    if (c >= 0x80) {
      // Многобайтовый UTF-8: буквы и знаки считаем значимыми
      return true;
    }

    if (isalnum(c)) {
      return true;
    }
  }

  return false;
}

// Одиночные кавычки и скобки — часть текста, а «|», «~», «_» — мусор OCR
bool IsKeptPunctuation(const string& text) {
  static const string allowed = ".,!?;:()[]{}\"'-";

  if (text.empty() || text.size() > 2) {
    return false;
  }

  for (unsigned char c : text) {
    if (allowed.find(static_cast<char>(c)) == string::npos) {
      return false;
    }
  }

  return true;
}

bool StartsWithClosingPunctuation(const string& word) {
  if (word.empty()) {
    return false;
  }

  char c = word[0];

  return c == '.' || c == ',' || c == '!' || c == '?' || c == ';' || c == ':' ||
         c == ')' || c == ']' || c == '}' || c == '"' || c == '\'' ||
         c == '%';
}

bool EndsWithOpeningPunctuation(const string& text) {
  if (text.empty()) {
    return false;
  }

  char c = text.back();

  // Кавычка в начале строки — открывающая; после слова она уже закрывающая
  if (text.size() == 1 && (c == '"' || c == '\'')) {
    return true;
  }

  return c == '(' || c == '[' || c == '{';
}

void AppendWordToLine(string& text, const string& word) {
  if (text.empty()) {
    text = word;

    return;
  }

  if (StartsWithClosingPunctuation(word) || EndsWithOpeningPunctuation(text)) {
    text += word;

    return;
  }

  text += ' ';
  text += word;
}

// TSV: level page block par line word left top width height conf text
bool ParseOcrTsv(const string& content, vector<OcrWord>& words) {
  words.clear();

  size_t position = 0;

  bool firstRow = true;

  while (position <= content.size()) {
    size_t end = content.find('\n', position);

    if (end == string::npos) {
      end = content.size();
    }

    string row = content.substr(position, end - position);

    position = end + 1;

    if (!row.empty() && row.back() == '\r') {
      row.pop_back();
    }

    if (row.empty()) {
      continue;
    }

    // BOM и заголовок таблицы пропускаем
    if (firstRow) {
      firstRow = false;

      if (row.size() >= 3 && static_cast<unsigned char>(row[0]) == 0xEF &&
          static_cast<unsigned char>(row[1]) == 0xBB &&
          static_cast<unsigned char>(row[2]) == 0xBF) {
        row.erase(0, 3);
      }

      if (row.rfind("level\t", 0) == 0) {
        continue;
      }
    }

    vector<string> fields = SplitTsvFields(row, 12);

    if (fields.size() < 12) {
      continue;
    }

    int level = 0;

    if (!ParseIntField(fields[0], level) || level != 5) {
      continue;
    }

    OcrWord word;

    if (!ParseIntField(fields[2], word.block) ||
        !ParseIntField(fields[3], word.paragraph) ||
        !ParseIntField(fields[4], word.line) ||
        !ParseIntField(fields[5], word.index) ||
        !ParseIntField(fields[6], word.left) ||
        !ParseIntField(fields[7], word.top) ||
        !ParseIntField(fields[8], word.width) ||
        !ParseIntField(fields[9], word.height)) {
      continue;
    }

    if (!ParseFloatField(fields[10], word.confidence)) {
      continue;
    }

    word.text = fields[11];

    if (word.text.empty()) {
      continue;
    }

    // NaN не проходит сравнение: проверяем именно "не меньше порога"
    if (!(word.confidence >= kOcrMinWordConfidence)) {
      continue;
    }

    if (!HasLetterOrDigit(word.text) && !IsKeptPunctuation(word.text)) {
      continue;
    }

    words.push_back(word);
  }

  return !words.empty();
}

int MedianValue(vector<int> values) {
  if (values.empty()) {
    return 0;
  }

  sort(values.begin(), values.end());

  return values[values.size() / 2];
}

// Рамка строки по рамкам слов. tesseract иногда отдаёт слово с высотой
// в разы больше строки (захватывает выносной элемент соседней строки),
// и тогда min/max по словам раздувают всю строку: она перестаёт склеиваться
// с соседями, а кегль абзаца из одной строки получается завышенным.
// Отбрасываем такие вертикальные выбросы.
void ComputeLineBox(const vector<OcrWord>& words, OcrLine& line) {
  if (words.empty()) {
    return;
  }

  vector<int> tops;
  vector<int> bottoms;
  vector<int> heights;

  tops.reserve(words.size());
  bottoms.reserve(words.size());
  heights.reserve(words.size());

  for (const OcrWord& word : words) {
    tops.push_back(word.top);
    bottoms.push_back(word.top + word.height);
    heights.push_back(word.height);
  }

  int medianTop = MedianValue(tops);
  int medianBottom = MedianValue(bottoms);
  int medianHeight = MedianValue(heights);

  // Обычное слово с выносными элементами выходит за медианную полосу
  // не больше чем на половину высоты строки
  int margin = max(3, medianHeight / 2);

  bool hasBox = false;

  for (const OcrWord& word : words) {
    int bottom = word.top + word.height;

    if (word.top < medianTop - margin || bottom > medianBottom + margin) {
      continue;
    }

    if (!hasBox) {
      line.left = word.left;
      line.top = word.top;
      line.right = word.left + word.width;
      line.bottom = bottom;

      hasBox = true;
    } else {
      line.left = min(line.left, word.left);
      line.top = min(line.top, word.top);
      line.right = max(line.right, word.left + word.width);
      line.bottom = max(line.bottom, bottom);
    }
  }

  // Страховка: если выбросами оказались все слова, берём полную рамку
  if (!hasBox) {
    for (const OcrWord& word : words) {
      int bottom = word.top + word.height;

      if (!hasBox) {
        line.left = word.left;
        line.top = word.top;
        line.right = word.left + word.width;
        line.bottom = bottom;

        hasBox = true;
      } else {
        line.left = min(line.left, word.left);
        line.top = min(line.top, word.top);
        line.right = max(line.right, word.left + word.width);
        line.bottom = max(line.bottom, bottom);
      }
    }
  }
}

bool BuildOcrLines(const vector<OcrWord>& words, vector<OcrLine>& lines) {
  lines.clear();

  if (words.empty()) {
    return false;
  }

  // Порядок страницы: блок, абзац, строка, слово
  vector<OcrWord> sorted = words;

  stable_sort(sorted.begin(), sorted.end(),
              [](const OcrWord& first, const OcrWord& second) {
                if (first.block != second.block) {
                  return first.block < second.block;
                }

                if (first.paragraph != second.paragraph) {
                  return first.paragraph < second.paragraph;
                }

                if (first.line != second.line) {
                  return first.line < second.line;
                }

                return first.index < second.index;
              });

  OcrLine current;

  // Слова текущей строки: по ним считается рамка без вертикальных выбросов
  vector<OcrWord> lineWords;

  bool hasLine = false;

  for (const OcrWord& word : sorted) {
    bool sameLine = hasLine && current.block == word.block &&
                    current.paragraph == word.paragraph &&
                    current.line == word.line;

    if (hasLine && !sameLine) {
      ComputeLineBox(lineWords, current);

      if (HasLetterOrDigit(current.text)) {
        lines.push_back(current);
      }

      hasLine = false;
      lineWords.clear();
    }

    if (!hasLine) {
      current = OcrLine();
      current.block = word.block;
      current.paragraph = word.paragraph;
      current.line = word.line;

      hasLine = true;
    }

    lineWords.push_back(word);

    AppendWordToLine(current.text, word.text);

    if (current.firstWordWidth == 0 && HasLetterOrDigit(word.text)) {
      current.firstWordWidth = word.width;
    }
  }

  if (hasLine) {
    ComputeLineBox(lineWords, current);

    if (HasLetterOrDigit(current.text)) {
      lines.push_back(current);
    }
  }

  return !lines.empty();
}

bool RunOCR(vector<OcrLine>& lines, string& fullText, wstring& error) {
  lines.clear();

  fullText.clear();

  error.clear();

  if (tesseractPath.empty()) {
    error = L"Не найден tesseract.exe";

    return false;
  }

  // Пути абсолютные и в кавычках: пробелы в Program Files ломают командную строку
  // tsv — таблица с координатами слов; txt без координат больше не нужен
  wstring command = L"\"" + tesseractPath + L"\" \"" + selectionBmpPath +
                    L"\" \"" + ocrResultBasePath + L"\" -l eng tsv";

  vector<wchar_t> commandLine(command.begin(), command.end());

  commandLine.push_back(L'\0');

  STARTUPINFOW si{};

  si.cb = sizeof(si);
  si.dwFlags = STARTF_USESHOWWINDOW;
  si.wShowWindow = SW_HIDE;

  PROCESS_INFORMATION pi{};

  BOOL started = CreateProcessW(
      tesseractPath.c_str(), commandLine.data(), nullptr, nullptr, FALSE,
      CREATE_NO_WINDOW, nullptr, workDirectory.c_str(), &si, &pi);

  if (!started) {
    error = L"Не удалось запустить tesseract.exe";

    // Снимок уже создан — не оставляем его в %TEMP%
    DeleteFileW(selectionBmpPath.c_str());
    DeleteFileW(ocrResultPath.c_str());

    return false;
  }

  DWORD waitResult = WaitForSingleObject(pi.hProcess, kTesseractTimeoutMs);

  if (waitResult == WAIT_TIMEOUT) {
    TerminateProcess(pi.hProcess, 1);

    WaitForSingleObject(pi.hProcess, 5000);

    CloseHandle(pi.hThread);
    CloseHandle(pi.hProcess);

    error = L"tesseract не ответил за " +
            to_wstring(kTesseractTimeoutMs / 1000) + L" секунд";

    DeleteFileW(selectionBmpPath.c_str());
    DeleteFileW(ocrResultPath.c_str());

    return false;
  }

  DWORD exitCode = 0;

  BOOL gotExitCode = GetExitCodeProcess(pi.hProcess, &exitCode);

  CloseHandle(pi.hThread);
  CloseHandle(pi.hProcess);

  if (!gotExitCode || exitCode != 0) {
    error = L"tesseract завершился с ошибкой";

    DeleteFileW(selectionBmpPath.c_str());
    DeleteFileW(ocrResultPath.c_str());

    return false;
  }

  filesystem::path ocrPath(ocrResultPath);

  // Размер проверяем до чтения: битый tsv не должен съесть память
  error_code sizeError;

  auto fileSize = filesystem::file_size(ocrPath, sizeError);

  if (!sizeError && fileSize > 16 * 1024 * 1024) {
    error = L"tesseract вернул слишком большой файл";

    DeleteFileW(selectionBmpPath.c_str());
    DeleteFileW(ocrResultPath.c_str());

    return false;
  }

  ifstream file(ocrPath, ios::binary);

  if (!file.is_open()) {
    error = L"tesseract не создал файл результата";

    DeleteFileW(selectionBmpPath.c_str());
    DeleteFileW(ocrResultPath.c_str());

    return false;
  }

  string content((istreambuf_iterator<char>(file)), istreambuf_iterator<char>());

  file.close();

  DeleteFileW(selectionBmpPath.c_str());
  DeleteFileW(ocrResultPath.c_str());

  vector<OcrWord> words;

  if (!ParseOcrTsv(content, words) || !BuildOcrLines(words, lines)) {
    error = L"Текст не распознан";

    return false;
  }

  for (const OcrLine& line : lines) {
    if (!fullText.empty()) {
      fullText += '\n';
    }

    fullText += line.text;
  }

  fullText = TrimSpaces(fullText);

  if (fullText.empty()) {
    error = L"Текст не распознан";

    return false;
  }

  return true;
}

bool EndsWithSentenceTerminator(const string& text) {
  if (text.empty()) {
    return false;
  }

  char c = text.back();

  return c == '.' || c == '!' || c == '?' || c == ':' || c == ';';
}

bool EndsWithHyphen(const string& text) {
  return !text.empty() && text.back() == '-';
}

bool StartsWithLowercase(const string& text) {
  for (char c : text) {
    // Кавычки и скобки перед словом не мешают определить регистр
    if (c == '"' || c == '\'' || c == '(' || c == '[' || c == ' ') {
      continue;
    }

    return c >= 'a' && c <= 'z';
  }

  return false;
}

void AppendParagraphText(string& text, const string& line) {
  if (text.empty()) {
    text = line;

    return;
  }

  // Перенос по слогам: "inter-" + "national" -> "international"
  if (EndsWithHyphen(text) && StartsWithLowercase(line)) {
    text.pop_back();
    text += line;

    return;
  }

  text += ' ';
  text += line;
}

// Правый край визуальной колонки для каждой строки: строки с тем же левым
// краем и похожей высотой — одна колонка, её ширина равна самой длинной строке
void ComputeColumnRights(const vector<OcrLine>& lines, vector<int>& rights) {
  rights.assign(lines.size(), 0);

  for (size_t i = 0; i < lines.size(); ++i) {
    int right = lines[i].right;

    for (size_t j = 0; j < lines.size(); ++j) {
      if (i == j) {
        continue;
      }

      int minHeight = min(lines[i].Height(), lines[j].Height());
      int maxHeight = max(lines[i].Height(), lines[j].Height());

      if (minHeight <= 0) {
        continue;
      }

      // Заголовок другого кегля не должен задавать ширину колонки
      if (maxHeight * 100 > minHeight * 180) {
        continue;
      }

      // Колонку образуют строки с тем же левым краем
      // Допуск растёт с высотой строки: отступ первой строки не рвёт колонку
      int tolerance = max(8, minHeight);

      if (std::abs(lines[i].left - lines[j].left) > tolerance) {
        continue;
      }

      int overlap = min(lines[i].right, lines[j].right) -
                    max(lines[i].left, lines[j].left);

      if (overlap <= 0) {
        continue;
      }

      right = max(right, lines[j].right);
    }

    rights[i] = right;
  }
}

// Поместилось бы первое слово следующей строки в остаток предыдущей?
// Если да, перенос был осознанным — это новый абзац/пункт.
bool NextWordWouldFit(const OcrLine& previous, const OcrLine& next,
                      int columnRight) {
  int freeSpace = columnRight - previous.right;

  if (freeSpace <= 0 || next.firstWordWidth <= 0) {
    return false;
  }

  int spaceWidth = max(2, min(previous.Height(), next.Height()) / 4);

  // Допуск на разброс рамок OCR: делим абзац только при явном запасе места
  int tolerance = max(2, spaceWidth / 2);

  return freeSpace >= next.firstWordWidth + spaceWidth + tolerance;
}

// Шаг сетки строк оригинала: медиана расстояний между top соседних строк
// одного столбца. Порог склейки должен опираться на межстрочный интервал
// вёрстки, а не на высоту глифов: она гуляет от выносных элементов.
int EstimateLinePitch(const vector<OcrLine>& lines) {
  vector<int> steps;

  for (size_t i = 1; i < lines.size(); ++i) {
    const OcrLine& previous = lines[i - 1];
    const OcrLine& next = lines[i];

    int minHeight = min(previous.Height(), next.Height());

    if (minHeight <= 0) {
      continue;
    }

    // Только строки одного столбца
    if (abs(next.left - previous.left) > max(2, minHeight / 4)) {
      continue;
    }

    int overlap =
        min(previous.right, next.right) - max(previous.left, next.left);
    int minWidth = min(previous.Width(), next.Width());

    if (minWidth <= 0 || overlap * 100 < minWidth * 50) {
      continue;
    }

    int step = next.top - previous.top;

    // Правдоподобный шаг: не меньше высоты строки и не больше 2.5 высот
    if (step < minHeight || step > minHeight * 5 / 2) {
      continue;
    }

    steps.push_back(step);
  }

  return MedianValue(steps);
}

// Соседние строки — один абзац, если это перенос вёрсткой, а не другой элемент
bool ShouldMergeLines(const OcrLine& previous, const OcrLine& next,
                      int previousColumnRight, int linePitch) {
  int minHeight = min(previous.Height(), next.Height());
  int maxHeight = max(previous.Height(), next.Height());

  if (minHeight <= 0) {
    return false;
  }

  // Разная высота — разные элементы интерфейса
  // Порог 1.5: у строк с выносными элементами высота рамки OCR заметно гуляет
  if (maxHeight * 100 > minHeight * 150) {
    return false;
  }

  int gap = next.top - previous.bottom;

  // Лимит зазора — от шага сетки строк, если его удалось оценить.
  // Высота глифов остаётся запасным вариантом: она зависит от содержимого
  // строки (есть ли "p"/"g"), а не от межстрочного интервала.
  int gapLimit = minHeight * 6 / 10;

  if (linePitch > 0 && linePitch <= minHeight * 5 / 2) {
    gapLimit = max(gapLimit, linePitch * 6 / 10);
  }

  if (gap > max(3, gapLimit) || gap < -(minHeight / 2)) {
    return false;
  }

  int overlap = min(previous.right, next.right) - max(previous.left, next.left);
  int minWidth = min(previous.Width(), next.Width());

  if (overlap <= 0 || minWidth <= 0) {
    return false;
  }

  if (overlap * 100 < minWidth * 30) {
    return false;
  }

  // Точка или двоеточие в конце — скорее новый смысловой блок
  if (EndsWithSentenceTerminator(previous.text)) {
    return false;
  }

  if (EndsWithHyphen(previous.text)) {
    return true;
  }

  // Строка-продолжение начинается со строчной буквы: так выглядит перенос
  if (StartsWithLowercase(next.text)) {
    return true;
  }

  // Заглавная буква сама по себе не решает: если первое слово не помещалось
  // в остаток предыдущей строки, это перенос, а не новый абзац
  if (previousColumnRight > 0 &&
      NextWordWouldFit(previous, next, previousColumnRight)) {
    return false;
  }

  return true;
}

void FinalizeParagraph(OcrParagraph& paragraph, int totalLineHeight,
                       vector<OcrParagraph>& paragraphs) {
  paragraph.lineHeight =
      paragraph.lineCount > 0 ? totalLineHeight / paragraph.lineCount : 0;

  // Шаг сетки строк оригинала: середина между top первой и последней строки
  if (paragraph.lineTops.size() > 1) {
    int first = paragraph.lineTops.front();

    int last = paragraph.lineTops.back();

    paragraph.pitch = (last - first) / static_cast<int>(paragraph.lineTops.size() - 1);
  }

  if (paragraph.pitch < 0) {
    paragraph.pitch = 0;
  }

  // 0.85 от высоты видимой рамки глифов примерно равно кеглю оригинала
  int base = paragraph.lineHeight * 85 / 100;

  paragraph.baseFontSize = max(kMinFontSize, min(96, base));

  if (!paragraph.source.empty() && HasLetterOrDigit(paragraph.source)) {
    // id выдаём только принятым абзацам, чтобы не было дыр и дубликатов
    paragraph.id = static_cast<int>(paragraphs.size());

    paragraphs.push_back(paragraph);
  }
}

void BuildOcrParagraphs(const vector<OcrLine>& lines,
                        vector<OcrParagraph>& paragraphs) {
  paragraphs.clear();

  // Ширину колонки считаем один раз на все строки
  vector<int> columnRights;

  ComputeColumnRights(lines, columnRights);

  // Шаг сетки строк считаем один раз на весь снимок
  int linePitch = EstimateLinePitch(lines);

  OcrParagraph current;

  bool hasParagraph = false;

  OcrLine previousLine;

  size_t previousIndex = 0;

  int totalLineHeight = 0;

  for (size_t index = 0; index < lines.size(); ++index) {
    const OcrLine& line = lines[index];

    if (line.text.empty()) {
      continue;
    }

    bool merge = hasParagraph && ShouldMergeLines(
                                     previousLine, line,
                                     columnRights[previousIndex], linePitch);

    if (hasParagraph && !merge) {
      FinalizeParagraph(current, totalLineHeight, paragraphs);

      hasParagraph = false;
    }

    if (!hasParagraph) {
      current = OcrParagraph();
      current.left = line.left;
      current.top = line.top;
      current.right = line.right;
      current.bottom = line.bottom;
      current.source = line.text;
      current.lineCount = 1;
      current.lineTops.push_back(line.top);

      totalLineHeight = line.Height();

      hasParagraph = true;
    } else {
      current.left = min(current.left, line.left);
      current.top = min(current.top, line.top);
      current.right = max(current.right, line.right);
      current.bottom = max(current.bottom, line.bottom);
      current.lineCount += 1;
      current.lineTops.push_back(line.top);

      totalLineHeight += line.Height();

      AppendParagraphText(current.source, line.text);
    }

    previousLine = line;

    previousIndex = index;
  }

  if (hasParagraph) {
    FinalizeParagraph(current, totalLineHeight, paragraphs);
  }
}

// Абзацы в одном столбце: тот же левый край и общая площадь по горизонтали
bool SameVisualColumn(const OcrParagraph& first, const OcrParagraph& second) {
  int minHeight = min(first.lineHeight, second.lineHeight);

  if (minHeight <= 0) {
    return false;
  }

  if (abs(second.left - first.left) > max(2, minHeight / 4)) {
    return false;
  }

  int overlap = min(first.right, second.right) - max(first.left, second.left);
  int minWidth = min(first.Width(), second.Width());

  return minWidth > 0 && overlap * 100 >= minWidth * 50;
}

// Шаг строки оригинала: берём его у многострочных абзацев — это реальный
// line-height текста, а не отступ между соседними элементами.
int EstimateColumnPitch(const vector<OcrParagraph>& paragraphs) {
  vector<int> pitches;

  for (const OcrParagraph& paragraph : paragraphs) {
    if (paragraph.lineCount >= 2 && paragraph.pitch > 0) {
      pitches.push_back(paragraph.pitch);
    }
  }

  return MedianValue(pitches);
}

// Один кегль для блоков, которые визуально продолжают друг друга.
// Кегль абзаца считается по средней высоте рамок его строк, а высота рамки
// зависит от выносных элементов: строка с "p" и "g" выше строки без них.
// Поэтому соседние куски одного текста получают разный кегль, хотя шрифт
// на экране один и тот же. Внутри визуального прогона берём общую высоту
// строки — нижнюю медиану, взвешенную по количеству строк.
void NormalizeRunFontSizes(vector<OcrParagraph>& paragraphs) {
  int pitch = EstimateColumnPitch(paragraphs);

  size_t index = 0;

  while (index < paragraphs.size()) {
    size_t end = index;

    const OcrParagraph& runStart = paragraphs[index];

    while (end + 1 < paragraphs.size()) {
      const OcrParagraph& previous = paragraphs[end];
      const OcrParagraph& next = paragraphs[end + 1];

      if (!SameVisualColumn(runStart, next) ||
          !SameVisualColumn(previous, next)) {
        break;
      }

      int minHeight = min(previous.lineHeight, next.lineHeight);

      if (minHeight <= 0) {
        break;
      }

      // Соседняя строка того же текста отстоит на один-полтора шага сетки;
      // отдельный элемент (заголовок, подпись) — дальше
      int step = next.top - previous.top;

      // Шаг сетки другого столбца для этой высоты строки неправдоподобен
      int columnPitch =
          (pitch > 0 && pitch <= minHeight * 3) ? pitch : 0;

      int stepLimit = max(4, max(minHeight * 3 / 2, columnPitch * 3 / 2));

      if (step <= 0 || step > stepLimit) {
        break;
      }

      ++end;
    }

    if (end > index) {
      // Высота строки и количество строк каждого абзаца прогона
      vector<pair<int, int>> heights;

      int totalLines = 0;

      for (size_t i = index; i <= end; ++i) {
        int lineCount = max(1, paragraphs[i].lineCount);

        heights.push_back(make_pair(paragraphs[i].lineHeight, lineCount));

        totalLines += lineCount;
      }

      sort(heights.begin(), heights.end());

      // Нижняя медиана: завышенная высота от выброса не задаёт кегль прогона
      int target = (totalLines + 1) / 2;

      int accumulated = 0;

      int runLineHeight = heights.front().first;

      for (const pair<int, int>& item : heights) {
        accumulated += item.second;

        if (accumulated >= target) {
          runLineHeight = item.first;

          break;
        }
      }

      if (runLineHeight > 0) {
        int fontSize = max(kMinFontSize, min(96, runLineHeight * 85 / 100));

        for (size_t i = index; i <= end; ++i) {
          paragraphs[i].lineHeight = runLineHeight;
          paragraphs[i].baseFontSize = fontSize;
        }
      }
    }

    index = end + 1;
  }
}

HFONT CreateTranslationFont(int fontSize) {
  return CreateFontW(-fontSize, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE,
                     DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                     ANTIALIASED_QUALITY, DEFAULT_PITCH | FF_DONTCARE,
                     L"Segoe UI");
}

int MeasureTextHeight(HDC hdc, const wstring& text, int width, int fontSize) {
  if (!hdc || text.empty() || width <= 0 || fontSize <= 0) {
    return 0;
  }

  HFONT font = CreateTranslationFont(fontSize);

  if (!font) {
    return 0;
  }

  HGDIOBJ oldFont = SelectObject(hdc, font);

  RECT rect{0, 0, width, 0};

  DrawTextW(hdc, text.c_str(), -1, &rect,
            DT_LEFT | DT_TOP | DT_WORDBREAK | DT_NOPREFIX | DT_EDITCONTROL |
                DT_CALCRECT);

  SelectObject(hdc, oldFont);

  DeleteObject(font);

  return rect.bottom - rect.top;
}

int MeasureSingleLineHeight(HDC hdc, const wstring& text, int fontSize) {
  return MeasureTextHeight(hdc, text, 100000, fontSize);
}

int MeasureLineWidth(HDC hdc, const wstring& text) {
  if (!hdc || text.empty()) {
    return 0;
  }

  SIZE size{};

  if (!GetTextExtentPoint32W(hdc, text.c_str(),
                             static_cast<int>(text.size()), &size)) {
    return 0;
  }

  return size.cx;
}

// Перенос перевода по словам: строки рисуем сами, чтобы задать шаг сетки
// оригинала, а не интерлиньяж DrawText
vector<wstring> WrapTextToWidth(HDC hdc, const wstring& text, int width,
                                int fontSize) {
  vector<wstring> lines;

  if (!hdc || text.empty() || width <= 0 || fontSize <= 0) {
    return lines;
  }

  HFONT font = CreateTranslationFont(fontSize);

  if (!font) {
    lines.push_back(text);

    return lines;
  }

  HGDIOBJ oldFont = SelectObject(hdc, font);

  vector<wstring> words;
  vector<bool> breakBefore;

  wstring word;
  bool nextLine = false;

  for (wchar_t c : text) {
    if (c == L' ' || c == L'\t' || c == L'\r' || c == L'\n') {
      if (!word.empty()) {
        words.push_back(word);
        breakBefore.push_back(nextLine);
        word.clear();
        nextLine = false;
      }

      if (c == L'\r' || c == L'\n') {
        nextLine = true;
      }

      continue;
    }

    word += c;
  }

  if (!word.empty()) {
    words.push_back(word);
    breakBefore.push_back(nextLine);
  }

  wstring current;

  for (size_t i = 0; i < words.size(); ++i) {
    if (breakBefore[i]) {
      if (!current.empty()) {
        lines.push_back(current);
      }

      current = words[i];

      continue;
    }

    if (current.empty()) {
      current = words[i];

      continue;
    }

    wstring candidate = current + L' ' + words[i];

    if (MeasureLineWidth(hdc, candidate) <= width) {
      current = candidate;
    } else {
      lines.push_back(current);

      current = words[i];
    }
  }

  if (!current.empty()) {
    lines.push_back(current);
  }

  // Перевод без пробелов (URL, длинный токен) всё равно должен быть виден
  if (lines.empty() && !text.empty()) {
    lines.push_back(text);
  }

  SelectObject(hdc, oldFont);

  DeleteObject(font);

  return lines;
}

// Ширина абзаца фиксирована, поэтому кэш переноса ключуется только кеглем
vector<wstring> GetWrappedLines(HDC hdc, const OcrParagraph& paragraph,
                                int width, int fontSize,
                                vector<pair<int, vector<wstring>>>& cache) {
  for (const auto& entry : cache) {
    if (entry.first == fontSize) {
      return entry.second;
    }
  }

  vector<wstring> lines =
      WrapTextToWidth(hdc, paragraph.translation, width, fontSize);

  cache.push_back(make_pair(fontSize, lines));

  return lines;
}

// Блоки в одной колонке: перекрытие не меньше половины узкого блока
bool SameVerticalFlow(int leftA, int rightA, int leftB, int rightB) {
  int overlap = min(rightA, rightB) - max(leftA, leftB);
  int minWidth = min(rightA - leftA, rightB - leftB);

  if (overlap <= 0 || minWidth <= 0) {
    return false;
  }

  return overlap * 100 >= minWidth * 50;
}

int FreeSpaceRight(const vector<OcrParagraph>& paragraphs, int index,
                   int windowWidth) {
  const OcrParagraph& paragraph = paragraphs[index];

  int limit = windowWidth - kLayoutMargin;

  for (size_t q = 0; q < paragraphs.size(); ++q) {
    if (static_cast<int>(q) == index) {
      continue;
    }

    const OcrParagraph& other = paragraphs[q];

    int overlap =
        min(paragraph.bottom, other.bottom) - max(paragraph.top, other.top);

    if (overlap <= 0) {
      continue;
    }

    if (other.left >= paragraph.right) {
      limit = min(limit, other.left - kMinExpandGap);

      continue;
    }

    // Справа уже есть текст: расширяться некуда
    if (other.right > paragraph.right) {
      return 0;
    }
  }

  int free = limit - paragraph.right;

  return free > 0 ? free : 0;
}

vector<int> ComputeLayoutWidths(HDC hdc,
                                const vector<OcrParagraph>& paragraphs,
                                int windowWidth) {
  vector<int> widths(paragraphs.size());

  for (size_t i = 0; i < paragraphs.size(); ++i) {
    widths[i] = max(8, paragraphs[i].Width());
  }

  // Однострочной метке ("Save") разрешаем занять пустое место справа,
  // если перевод не влезает в одну строку
  for (size_t i = 0; i < paragraphs.size(); ++i) {
    if (paragraphs[i].lineCount != 1 || paragraphs[i].translation.empty()) {
      continue;
    }

    int fontSize = paragraphs[i].baseFontSize;

    int singleLine =
        MeasureSingleLineHeight(hdc, paragraphs[i].translation, fontSize);

    int current =
        MeasureTextHeight(hdc, paragraphs[i].translation, widths[i], fontSize);

    if (singleLine <= 0 || current * 2 <= singleLine * 3) {
      continue;
    }

    int free = FreeSpaceRight(paragraphs, static_cast<int>(i), windowWidth);

    if (free < kMinExpandGap) {
      continue;
    }

    int expanded = widths[i] + free;

    int expandedHeight =
        MeasureTextHeight(hdc, paragraphs[i].translation, expanded, fontSize);

    if (expandedHeight > 0 && expandedHeight < current) {
      widths[i] = expanded;
    }
  }

  return widths;
}

bool TryLayoutParagraphs(
    HDC hdc, const vector<OcrParagraph>& paragraphs, const vector<int>& widths,
    const vector<int>& scales, int windowHeight, vector<TranslationBlock>& blocks,
    vector<vector<pair<int, vector<wstring>>>>& wrapCache) {
  int count = static_cast<int>(paragraphs.size());

  blocks.assign(count, TranslationBlock());

  vector<int> bottoms(count, 0);

  for (int i = 0; i < count; ++i) {
    int fontSize =
        max(kMinFontSize, paragraphs[i].baseFontSize * scales[i] / 100);

    vector<wstring> lines = GetWrappedLines(hdc, paragraphs[i], widths[i],
                                            fontSize, wrapCache[i]);

    int lineBox = max(fontSize, paragraphs[i].lineHeight * scales[i] / 100);

    // Сетка начинается с top первой строки оригинала
    int baseTop = paragraphs[i].lineTops.empty()
                      ? paragraphs[i].top
                      : paragraphs[i].lineTops.front();

    int pitch = paragraphs[i].pitch;

    // Однострочный абзац: если перевод всё же перенёсся, берём обычный шаг
    if (pitch <= 0) {
      pitch = max(fontSize + 2, lineBox + lineBox / 4);
    }

    int shift = 0;

    for (int j = 0; j < i; ++j) {
      // Толкать вниз может только блок выше в той же колонке
      if (paragraphs[j].top > paragraphs[i].top) {
        continue;
      }

      if (!SameVerticalFlow(paragraphs[i].left, paragraphs[i].left + widths[i],
                            paragraphs[j].left,
                            paragraphs[j].left + widths[j])) {
        continue;
      }

      shift = max(shift, bottoms[j] + kParagraphGap - baseTop);
    }

    vector<int> lineTops(lines.size(), 0);

    for (size_t k = 0; k < lines.size(); ++k) {
      int slotTop = baseTop + static_cast<int>(k) * pitch;

      // Первые строки перевода стоят ровно на уровнях строк оригинала
      if (k < paragraphs[i].lineTops.size()) {
        slotTop = paragraphs[i].lineTops[k];
      }

      lineTops[k] = slotTop + shift;
    }

    blocks[i].text = paragraphs[i].translation;
    blocks[i].lines = lines;
    blocks[i].lineTops = lineTops;
    blocks[i].left = paragraphs[i].left;
    blocks[i].right = paragraphs[i].left + widths[i];
    blocks[i].fontSize = fontSize;

    if (lineTops.empty()) {
      blocks[i].top = baseTop + shift;
      blocks[i].bottom = blocks[i].top;
    } else {
      int minTop = lineTops.front();

      int maxBottom = lineTops.front() + lineBox;

      for (int lineTop : lineTops) {
        minTop = min(minTop, lineTop);

        maxBottom = max(maxBottom, lineTop + lineBox);
      }

      blocks[i].top = minTop;
      blocks[i].bottom = maxBottom;
    }

    bottoms[i] = blocks[i].bottom;
  }

  int maxBottom = 0;

  for (int i = 0; i < count; ++i) {
    maxBottom = max(maxBottom, bottoms[i]);
  }

  return maxBottom <= windowHeight - kLayoutMargin;
}

vector<TranslationBlock> LayoutParagraphs(
    const vector<OcrParagraph>& paragraphs, int windowWidth, int windowHeight) {
  vector<TranslationBlock> result;

  if (paragraphs.empty() || windowWidth < 32 || windowHeight < 24) {
    return result;
  }

  HDC hdc = CreateCompatibleDC(nullptr);

  if (!hdc) {
    return result;
  }

  vector<int> widths = ComputeLayoutWidths(hdc, paragraphs, windowWidth);

  vector<int> scales(paragraphs.size(), 100);

  // Перенос по кеглям кэшируется: перебор масштаба не создаёт шрифты заново
  vector<vector<pair<int, vector<wstring>>>> wrapCache(paragraphs.size());

  bool fits = false;

  // Общий коэффициент: уменьшаем все абзацы одинаково, пока не влезет
  for (int scale = 100; scale >= kGlobalScaleMin; scale -= 2) {
    fill(scales.begin(), scales.end(), scale);

    if (TryLayoutParagraphs(hdc, paragraphs, widths, scales, windowHeight,
                            result, wrapCache)) {
      fits = true;

      break;
    }
  }

  if (!fits) {
    // Пол 0.8 не помог: нижним абзацам разрешаем меньший кегль
    fill(scales.begin(), scales.end(), kGlobalScaleMin);

    TryLayoutParagraphs(hdc, paragraphs, widths, scales, windowHeight, result,
                        wrapCache);

    int guard = 0;

    while (!TryLayoutParagraphs(hdc, paragraphs, widths, scales, windowHeight,
                                result, wrapCache) &&
           guard++ < 400) {
      int bottomMost = -1;
      int bottomValue = -1;

      for (size_t i = 0; i < result.size(); ++i) {
        if (result[i].bottom > bottomValue &&
            scales[i] > kParagraphScaleMin &&
            result[i].fontSize > kMinFontSize) {
          bottomValue = result[i].bottom;
          bottomMost = static_cast<int>(i);
        }
      }

      if (bottomMost < 0) {
        break;
      }

      scales[bottomMost] -= 2;
    }
  }

  DeleteDC(hdc);

  return result;
}

// Палитра абзаца: подложка тон-в-тон со старым текстом, новый текст —
// противоположный по светлоте. Считается по снимку выделения.
struct ParagraphStyle {
  COLORREF plate = RGB(32, 32, 32);
  COLORREF text = RGB(255, 255, 255);
};

struct HslColor {
  double hue = 0.0;
  double saturation = 0.0;
  double lightness = 0.0;
};

double Clamp01(double value) {
  if (value < 0.0) {
    return 0.0;
  }

  if (value > 1.0) {
    return 1.0;
  }

  return value;
}

double SrgbToLinear(double value) {
  value = Clamp01(value);

  if (value <= 0.04045) {
    return value / 12.92;
  }

  return pow((value + 0.055) / 1.055, 2.4);
}

double ColorLuminance(COLORREF color) {
  double r = SrgbToLinear(GetRValue(color) / 255.0);
  double g = SrgbToLinear(GetGValue(color) / 255.0);
  double b = SrgbToLinear(GetBValue(color) / 255.0);

  return 0.2126 * r + 0.7152 * g + 0.0722 * b;
}

HslColor RgbToHsl(COLORREF color) {
  double r = GetRValue(color) / 255.0;
  double g = GetGValue(color) / 255.0;
  double b = GetBValue(color) / 255.0;

  double maximum = max(r, max(g, b));
  double minimum = min(r, min(g, b));
  double delta = maximum - minimum;

  HslColor result;

  result.lightness = (maximum + minimum) / 2.0;

  if (delta <= 0.0001) {
    return result;
  }

  result.saturation =
      result.lightness > 0.5
          ? delta / (2.0 - maximum - minimum)
          : delta / (maximum + minimum);

  if (maximum == r) {
    result.hue = (g - b) / delta + (g < b ? 6.0 : 0.0);
  } else if (maximum == g) {
    result.hue = (b - r) / delta + 2.0;
  } else {
    result.hue = (r - g) / delta + 4.0;
  }

  result.hue /= 6.0;

  return result;
}

COLORREF HslToRgb(const HslColor& color) {
  double hue = color.hue;

  while (hue < 0.0) {
    hue += 1.0;
  }

  while (hue >= 1.0) {
    hue -= 1.0;
  }

  double saturation = Clamp01(color.saturation);
  double lightness = Clamp01(color.lightness);

  if (saturation <= 0.0001) {
    int value = static_cast<int>(lightness * 255.0 + 0.5);

    return RGB(value, value, value);
  }

  double q = lightness < 0.5
                 ? lightness * (1.0 + saturation)
                 : lightness + saturation - lightness * saturation;

  double p = 2.0 * lightness - q;

  auto hueToRgb = [p, q](double t) {
    if (t < 0.0) {
      t += 1.0;
    }

    if (t > 1.0) {
      t -= 1.0;
    }

    if (t < 1.0 / 6.0) {
      return p + (q - p) * 6.0 * t;
    }

    if (t < 0.5) {
      return q;
    }

    if (t < 2.0 / 3.0) {
      return p + (q - p) * (2.0 / 3.0 - t) * 6.0;
    }

    return p;
  };

  int r = static_cast<int>(hueToRgb(hue + 1.0 / 3.0) * 255.0 + 0.5);
  int g = static_cast<int>(hueToRgb(hue) * 255.0 + 0.5);
  int b = static_cast<int>(hueToRgb(hue - 1.0 / 3.0) * 255.0 + 0.5);

  return RGB(r, g, b);
}

// Тёмная плашка должна давать с белым текстом запас контраста даже сквозь
// прозрачность; светлая — с тёмным текстом
COLORREF MakePlateColor(COLORREF hueSource, bool dark) {
  HslColor base = RgbToHsl(hueSource);

  base.saturation = min(base.saturation, dark ? 0.55 : 0.45);

  if (dark) {
    for (int step = 100; step >= 0; --step) {
      base.lightness = step / 100.0;

      COLORREF candidate = HslToRgb(base);

      if (ColorLuminance(candidate) <= 0.030) {
        return candidate;
      }
    }

    return RGB(0, 0, 0);
  }

  for (int step = 0; step <= 100; ++step) {
    base.lightness = step / 100.0;

    COLORREF candidate = HslToRgb(base);

    if (ColorLuminance(candidate) >= 0.60) {
      return candidate;
    }
  }

  return RGB(255, 255, 255);
}

ParagraphStyle ComputeParagraphStyle(const OcrParagraph& paragraph,
                                     const SelectionImage& image) {
  ParagraphStyle style;

  if (image.Empty()) {
    return style;
  }

  int left = max(0, paragraph.left);
  int top = max(0, paragraph.top);
  int right = min(image.width, paragraph.right);
  int bottom = min(image.height, paragraph.bottom);

  if (right - left < 2 || bottom - top < 2) {
    return style;
  }

  long long area = static_cast<long long>(right - left) * (bottom - top);

  int step = max(1, static_cast<int>(sqrt(static_cast<double>(area) / 4000.0)));

  int bins[32] = {};

  long long sumR[32] = {};
  long long sumG[32] = {};
  long long sumB[32] = {};

  int sampleCount = 0;

  for (int py = top; py < bottom; py += step) {
    const unsigned char* row =
        image.pixels.data() + static_cast<size_t>(py) * image.width * 4;

    for (int px = left; px < right; px += step) {
      const unsigned char* pixel = row + static_cast<size_t>(px) * 4;

      int b = pixel[0];
      int g = pixel[1];
      int r = pixel[2];

      int luma = (77 * r + 150 * g + 29 * b) >> 8;
      int bin = min(31, luma >> 3);

      bins[bin]++;
      sumR[bin] += r;
      sumG[bin] += g;
      sumB[bin] += b;
      sampleCount++;
    }
  }

  if (sampleCount == 0) {
    return style;
  }

  // Самый частый уровень яркости — фон; буквы занимают меньшую площадь
  int backgroundBin = 0;

  for (int bin = 1; bin < 32; ++bin) {
    if (bins[bin] > bins[backgroundBin]) {
      backgroundBin = bin;
    }
  }

  COLORREF background =
      RGB(static_cast<int>(sumR[backgroundBin] / bins[backgroundBin]),
          static_cast<int>(sumG[backgroundBin] / bins[backgroundBin]),
          static_cast<int>(sumB[backgroundBin] / bins[backgroundBin]));

  int backgroundCenter = backgroundBin * 8 + 4;

  long long textR = 0;
  long long textG = 0;
  long long textB = 0;

  int textCount = 0;

  for (int py = top; py < bottom; py += step) {
    const unsigned char* row =
        image.pixels.data() + static_cast<size_t>(py) * image.width * 4;

    for (int px = left; px < right; px += step) {
      const unsigned char* pixel = row + static_cast<size_t>(px) * 4;

      int b = pixel[0];
      int g = pixel[1];
      int r = pixel[2];

      int luma = (77 * r + 150 * g + 29 * b) >> 8;
      int difference = luma - backgroundCenter;

      if (difference < 0) {
        difference = -difference;
      }

      // Края антиалиасинга отбрасываем: нужен основной тон букв
      if (difference < 64) {
        continue;
      }

      textR += r;
      textG += g;
      textB += b;
      textCount++;
    }
  }

  COLORREF textColor;

  if (textCount < max(8, sampleCount / 200)) {
    // Буквы не выделились — берём противоположный фону нейтральный цвет
    textColor = ColorLuminance(background) > 0.35 ? RGB(0, 0, 0)
                                                  : RGB(255, 255, 255);
  } else {
    textColor = RGB(static_cast<int>(textR / textCount),
                    static_cast<int>(textG / textCount),
                    static_cast<int>(textB / textCount));
  }

  bool darkText = ColorLuminance(textColor) < ColorLuminance(background);

  // Оттенок плашки берём у более насыщенного из двух цветов: белый фон и
  // красный текст дают тёмно-красную плашку, тёмный фон и жёлтый текст —
  // светло-жёлтую
  HslColor backgroundHsl = RgbToHsl(background);
  HslColor textHsl = RgbToHsl(textColor);

  COLORREF hueSource =
      textHsl.saturation > backgroundHsl.saturation ? textColor : background;

  style.plate = MakePlateColor(hueSource, darkText);
  style.text = darkText ? RGB(250, 250, 250) : RGB(16, 16, 16);

  return style;
}

// Новые строки, которых не было в оригинале, получают палитру своего абзаца
void ApplyBlockStyles(const vector<OcrParagraph>& paragraphs,
                      const SelectionImage& image,
                      vector<TranslationBlock>& blocks) {
  size_t count = min(paragraphs.size(), blocks.size());

  for (size_t i = 0; i < count; ++i) {
    ParagraphStyle style = ComputeParagraphStyle(paragraphs[i], image);

    blocks[i].plateColor = style.plate;
    blocks[i].textColor = style.text;
  }
}

// Перевод по абзацам: просим у модели ровно один элемент на каждый id
const wchar_t* kGigaChatParagraphsPrompt =
    L"Ты — профессиональный переводчик. Пользователь присылает JSON вида "
    L"{\"paragraphs\":[{\"id\":0,\"text\":\"...\"}]}. "
    L"Переведи каждый text с английского на русский и верни строго JSON "
    L"{\"items\":[{\"id\":0,\"ru\":\"...\"}]}. "
    L"Для каждого абзаца ровно один элемент, id сохраняй без изменений. "
    L"Не объединяй абзацы и не дроби их на части. "
    L"Верни только перевод, без пояснений и транслитерации в скобках. "
    L"Сохраняй имена, числа, URL, e-mail, горячие клавиши и плейсхолдеры как в "
    L"оригинале. Если текст уже на русском, верни его без изменений.";

string BuildGigaChatParagraphsContent(
    const vector<OcrParagraph>& paragraphs, size_t begin, size_t end) {
  string content = "{\"paragraphs\":[";

  for (size_t i = begin; i < end; ++i) {
    if (i > begin) {
      content += ',';
    }

    // Слишком длинный абзац режем по границе слова: иначе 400/422 от модели
    string source = TruncateUtf8(paragraphs[i].source, 4000);

    content += "{\"id\":" + to_string(i) + ",\"text\":\"" +
               EscapeJsonString(source) + "\"}";
  }

  content += "]}";

  return content;
}

bool TranslateParagraphChunk(vector<OcrParagraph>& paragraphs, size_t begin,
                             size_t end, wstring& error) {
  string userContent = BuildGigaChatParagraphsContent(paragraphs, begin, end);

  size_t count = end - begin;

  for (int attempt = 0; attempt < 2; ++attempt) {
    DWORD statusCode = 0;

    string response;

    if (!SendGigaChatChatRequest(kGigaChatParagraphsPrompt, userContent,
                                 response, statusCode, error)) {
      return false;
    }

    // Токен мог истечь между запросами — обновляем и повторяем
    if (statusCode == 401 && attempt == 0) {
      gigachatAccessToken.clear();

      gigachatTokenDeadline = 0;

      if (!EnsureGigaChatToken(error)) {
        return false;
      }

      continue;
    }

    if (statusCode != 200) {
      error = DescribeGigaChatHttpError(statusCode);

      return false;
    }

    string finishReason;

    FindJsonString(response, "finish_reason", finishReason);

    if (finishReason == "blacklist") {
      error = L"GigaChat отклонил текст из-за фильтра содержимого";

      return false;
    }

    if (finishReason == "length") {
      error = L"GigaChat обрезал перевод: выделите область поменьше";

      return false;
    }

    string content;

    if (!FindJsonString(response, "content", content)) {
      error = L"GigaChat вернул ответ без перевода";

      return false;
    }

    vector<pair<int, string>> items;

    if (!ParseGigaChatItems(content, items)) {
      error = L"Не удалось разобрать JSON-ответ GigaChat";

      return false;
    }

    vector<wstring> translations(count);

    vector<bool> seen(count, false);

    bool valid = true;

    for (const auto& item : items) {
      int offset = item.first - static_cast<int>(begin);

      if (offset < 0 || offset >= static_cast<int>(count) ||
          seen[offset]) {
        valid = false;

        break;
      }

      wstring text = Utf8ToWide(TrimSpaces(item.second));

      if (text.empty()) {
        valid = false;

        break;
      }

      translations[offset] = text;

      seen[offset] = true;
    }

    if (valid) {
      for (size_t i = 0; i < count; ++i) {
        if (!seen[i]) {
          valid = false;

          break;
        }
      }
    }

    if (!valid) {
      // Модель вернула не то количество или другие id — один повтор
      error = L"GigaChat вернул перевод не для всех абзацев";

      continue;
    }

    for (size_t i = 0; i < count; ++i) {
      paragraphs[begin + i].translation = translations[i];
    }

    return true;
  }

  if (error.empty()) {
    error = L"GigaChat вернул перевод не для всех абзацев";
  }

  return false;
}

bool TranslateParagraphsGigaChat(vector<OcrParagraph>& paragraphs,
                                 wstring& error) {
  error.clear();

  if (!EnsureGigaChatToken(error)) {
    return false;
  }

  size_t index = 0;

  while (index < paragraphs.size()) {
    size_t end = index;
    size_t bytes = 0;

    // Пачки по ~5000 байт: меньше риск упереться в лимит ответа
    while (end < paragraphs.size()) {
      size_t estimate = paragraphs[end].source.size() + 32;

      if (end > index && (bytes + estimate > kGigaChatChunkBytes ||
                          end - index >= 25)) {
        break;
      }

      bytes += estimate;

      ++end;
    }

    if (!TranslateParagraphChunk(paragraphs, index, end, error)) {
      return false;
    }

    index = end;
  }

  return true;
}

bool TranslateParagraphsMyMemory(vector<OcrParagraph>& paragraphs,
                                 wstring& error) {
  error.clear();

  if (paragraphs.size() > kMyMemoryMaxParagraphs) {
    error = L"Слишком много абзацев для резервного перевода";

    return false;
  }

  for (size_t i = 0; i < paragraphs.size(); ++i) {
    string translated;

    wstring itemError;

    if (!TranslateTextMyMemory(paragraphs[i].source, translated, itemError)) {
      error = itemError;

      return false;
    }

    paragraphs[i].translation = Utf8ToWide(translated);

    // Без паузы MyMemory быстро отдаёт предупреждение о лимите
    if (i + 1 < paragraphs.size()) {
      Sleep(200);
    }
  }

  return true;
}

// Основной вход для построчного режима: GigaChat, затем MyMemory
bool TranslateParagraphs(vector<OcrParagraph>& paragraphs, wstring& error) {
  error.clear();

  if (paragraphs.empty()) {
    error = L"Нет текста для перевода";

    return false;
  }

  if (appConfig.useGigaChat) {
    wstring gigaError;

    if (TranslateParagraphsGigaChat(paragraphs, gigaError)) {
      return true;
    }

    if (!appConfig.fallbackToMyMemory) {
      error = gigaError;

      return false;
    }

    wstring myMemoryError;
    if (TranslateParagraphsMyMemory(paragraphs, myMemoryError)) {
      return true;
    }

    // Показываем обе причины: пользователь сам поймёт, какой сервис виноват
    if (myMemoryError.empty()) {
      error = gigaError;
    } else if (gigaError.empty()) {
      error = myMemoryError;
    } else {
      error = gigaError + L"; MyMemory: " + myMemoryError;
    }

    return false;
  }

  return TranslateParagraphsMyMemory(paragraphs, error);
}

// Раскладка не поместилась — показываем перевод одним блоком без нового запроса
string JoinParagraphTranslations(const vector<OcrParagraph>& paragraphs) {
  string text;

  for (const OcrParagraph& paragraph : paragraphs) {
    if (paragraph.translation.empty()) {
      continue;
    }

    if (!text.empty()) {
      text += "\n\n";
    }

    text += WideToUtf8(paragraph.translation);
  }

  return text;
}

DWORD WINAPI PipelineThread(LPVOID parameter) {
  SelectionJob* job = static_cast<SelectionJob*>(parameter);

  PipelineResult* result = new PipelineResult();

  result->x = job->x;
  result->y = job->y;
  result->width = job->width;
  result->height = job->height;

  vector<OcrLine> lines;

  vector<OcrParagraph> paragraphs;

  string fullText;

  wstring error;

  SelectionImage selectionImage;

  if (!SaveSelectionAsBmp(job->x, job->y, job->width, job->height,
                          selectionImage, error)) {
    result->error = error;
  } else if (!RunOCR(lines, fullText, error)) {
    result->error = error;
  } else {
    BuildOcrParagraphs(lines, paragraphs);

    NormalizeRunFontSizes(paragraphs);

    bool translated = false;

    if (!paragraphs.empty()) {
      wstring paragraphError;

      translated = TranslateParagraphs(paragraphs, paragraphError);

      if (!translated) {
        error = paragraphError;
      }
    }

    if (translated) {
      result->blocks = LayoutParagraphs(paragraphs, job->width, job->height);

      if (!result->blocks.empty()) {
        ApplyBlockStyles(paragraphs, selectionImage, result->blocks);

        // Снимок больше не нужен: не держим десятки мегабайт до конца потока
        selectionImage = SelectionImage();

        result->ok = true;
      } else {
        // Перевести удалось, но места в окне не хватило: повторный запрос
        // не нужен, показываем уже готовый перевод одним блоком
        result->text = JoinParagraphTranslations(paragraphs);

        if (!result->text.empty()) {
          result->ok = true;
        } else {
          error = L"Перевод пуст";
        }
      }
    } else if (TranslateText(fullText, result->text, error)) {
      // Абзацы не перевелись — откат к прежнему поведению: один сплошной перевод
      result->ok = true;
    }

    if (!result->ok) {
      result->error = error;
    }
  }

  // Без окна PostMessage(nullptr, ...) уйдёт в очередь потока и вернёт TRUE:
  // результат никто не заберёт, поэтому сначала проверяем окно
  if (!overlay || !PostMessage(overlay, WM_PIPELINE_DONE, 0,
                               reinterpret_cast<LPARAM>(result))) {
    delete result;
  }

  delete job;

  return 0;
}

RECT SelectionClientRect(POINT first, POINT second) {
  RECT rect{};

  rect.left = min(first.x, second.x) - screenLeft - 3;
  rect.top = min(first.y, second.y) - screenTop - 3;
  rect.right = max(first.x, second.x) - screenLeft + 3;
  rect.bottom = max(first.y, second.y) - screenTop + 3;

  return rect;
}

void DrawSelection(HDC hdc) {
  if (!dragging) {
    return;
  }

  int x1 = min(startPoint.x, currentPoint.x) - screenLeft;
  int y1 = min(startPoint.y, currentPoint.y) - screenTop;
  int x2 = max(startPoint.x, currentPoint.x) - screenLeft;
  int y2 = max(startPoint.y, currentPoint.y) - screenTop;

  HPEN pen = CreatePen(PS_SOLID, 2, RGB(255, 255, 255));

  if (!pen) {
    return;
  }

  HGDIOBJ oldPen = SelectObject(hdc, pen);

  HGDIOBJ oldBrush = SelectObject(hdc, GetStockObject(HOLLOW_BRUSH));

  Rectangle(hdc, x1, y1, x2, y2);

  SelectObject(hdc, oldBrush);
  SelectObject(hdc, oldPen);

  DeleteObject(pen);
}

void CopyText(wchar_t* destination, size_t capacity, const wstring& text) {
  if (capacity == 0) {
    return;
  }

  size_t length = min(text.size(), capacity - 1);

  memcpy(destination, text.c_str(), length * sizeof(wchar_t));

  destination[length] = L'\0';
}

bool AddTrayIcon() {
  trayIconData = {};

  trayIconData.cbSize = sizeof(trayIconData);
  trayIconData.hWnd = overlay;
  trayIconData.uID = 1;
  trayIconData.uFlags = NIF_ICON | NIF_MESSAGE | NIF_TIP;
  trayIconData.uCallbackMessage = WM_TRAYICON;

  if (!trayIconHandle) {
    trayIconHandle = static_cast<HICON>(LoadImageW(
        GetModuleHandleW(nullptr), MAKEINTRESOURCEW(101), IMAGE_ICON, 0, 0,
        LR_DEFAULTSIZE));
  }

  trayIconData.hIcon = trayIconHandle;

  CopyText(trayIconData.szTip, _countof(trayIconData.szTip),
           L"ScreenTranslator");

  trayIconAdded = Shell_NotifyIconW(NIM_ADD, &trayIconData) != FALSE;

  if (trayIconAdded) {
    trayIconData.uVersion = NOTIFYICON_VERSION_4;

    Shell_NotifyIconW(NIM_SETVERSION, &trayIconData);
  }

  return trayIconAdded;
}

void RemoveTrayIcon() {
  if (!trayIconAdded) {
    return;
  }

  Shell_NotifyIconW(NIM_DELETE, &trayIconData);

  trayIconAdded = false;
}

void ShowTrayBalloon(const wstring& title, const wstring& text) {
  if (!trayIconAdded) {
    return;
  }

  NOTIFYICONDATAW data = trayIconData;

  data.uFlags = NIF_INFO;
  data.dwInfoFlags = NIIF_WARNING;
  data.uTimeout = 5000;

  CopyText(data.szInfoTitle, _countof(data.szInfoTitle), title);
  CopyText(data.szInfo, _countof(data.szInfo), text);

  Shell_NotifyIconW(NIM_MODIFY, &data);
}

void HideTranslationWindow() {
  if (translationWindow && IsWindowVisible(translationWindow)) {
    ShowWindow(translationWindow, SW_HIDE);
  }
}

void BeginSelection() {
  if (selecting || busy) {
    return;
  }

  HideTranslationWindow();

  dragging = false;
  selecting = true;
  altKeySwallowed = false;

  InvalidateRect(overlay, nullptr, TRUE);

  ShowWindow(overlay, SW_SHOWNOACTIVATE);

  SetWindowPos(overlay, HWND_TOPMOST, screenLeft, screenTop, screenWidth,
               screenHeight, SWP_NOACTIVATE | SWP_SHOWWINDOW);

  SaveAndReleaseClipCursorForSelection();

  if (overlay) {
    SetTimer(overlay, IDT_SELECTION_GUARD, kSelectionGuardIntervalMs, nullptr);
  }
}

void CancelSelection() {
  selecting = false;
  dragging = false;

  if (overlay) {
    KillTimer(overlay, IDT_SELECTION_GUARD);

    ShowWindow(overlay, SW_HIDE);
  }

  RestoreClipCursorAfterSelection();
}

LRESULT CALLBACK MouseProc(int nCode, WPARAM wParam, LPARAM lParam) {
  if (nCode == HC_ACTION) {
    auto* mouse = reinterpret_cast<MSLLHOOKSTRUCT*>(lParam);

    if (wParam == WM_XBUTTONDOWN) {
      WORD button = HIWORD(mouse->mouseData);

      // Mouse 4 — скрыть окно перевода
      if (button == XBUTTON1) {
        if (translationWindow && IsWindowVisible(translationWindow)) {
          HideTranslationWindow();

          return 1;
        }
      }

      // Mouse 5 — начать выделение (пока идёт обработка, игнорируем)
      if (button == XBUTTON2) {
        if (!selecting && !busy) {
          BeginSelection();

          return 1;
        }

        // Повторное нажатие во время выделения отменяет его: если оверлей
        // перекрыт окном игры, пользователь должен иметь выход без мыши
        if (selecting) {
          CancelSelection();

          return 1;
        }
      }
    }

    if (selecting) {
      // Правый клик отменяет выделение — запасной выход, если рамка мешает
      if (wParam == WM_RBUTTONDOWN) {
        CancelSelection();

        return 1;
      }

      if (wParam == WM_MOUSEMOVE && dragging) {
        if (mouse->pt.x == currentPoint.x && mouse->pt.y == currentPoint.y) {
          return CallNextHookEx(mouseHook, nCode, wParam, lParam);
        }

        // Перерисовываем только область старой и новой рамки, а не весь экран
        RECT previous = SelectionClientRect(startPoint, currentPoint);

        RECT next = SelectionClientRect(startPoint, mouse->pt);

        RECT dirty{};

        dirty.left = min(previous.left, next.left);
        dirty.top = min(previous.top, next.top);
        dirty.right = max(previous.right, next.right);
        dirty.bottom = max(previous.bottom, next.bottom);

        currentPoint = mouse->pt;

        InvalidateRect(overlay, &dirty, FALSE);
      }

      // Движение выпускаем: иначе система не двигает курсор и рамку не
      // нарисовать. Клики, колесо и боковые кнопки в игру не пускаем.
      if (wParam == WM_MOUSEMOVE) {
        return CallNextHookEx(mouseHook, nCode, wParam, lParam);
      }

      return 1;
    }
  }

  return CallNextHookEx(mouseHook, nCode, wParam, lParam);
}

// Выделение рисуется удержанием Alt, а не ЛКМ: в играх с raw input нажатие
// ЛКМ доходит до игры в обход хука и может активировать событие/диалог.
LRESULT CALLBACK KeyboardProc(int nCode, WPARAM wParam, LPARAM lParam) {
  if (nCode == HC_ACTION) {
    auto* keyboard = reinterpret_cast<KBDLLHOOKSTRUCT*>(lParam);

    bool isAlt = keyboard->vkCode == VK_LMENU ||
                 keyboard->vkCode == VK_RMENU || keyboard->vkCode == VK_MENU;

    bool isDown = wParam == WM_KEYDOWN || wParam == WM_SYSKEYDOWN;
    bool isUp = wParam == WM_KEYUP || wParam == WM_SYSKEYUP;

    if (isAlt && (isDown || isUp)) {
      if (selecting) {
        if (isDown) {
          altKeySwallowed = true;

          if (!dragging) {
            POINT point{};

            GetCursorPos(&point);

            startPoint = point;
            currentPoint = point;
            dragging = true;

            InvalidateRect(overlay, nullptr, TRUE);
          }

          return 1;
        }

        if (isUp) {
          // Это отпускание того самого Alt, который мы начали на выделении
          altKeySwallowed = false;

          if (dragging) {
            POINT point{};

            GetCursorPos(&point);

            currentPoint = point;
            dragging = false;
            selecting = false;

            InvalidateRect(overlay, nullptr, TRUE);

            if (overlay) {
              PostMessage(overlay, WM_FINISH_SELECTION, 0, 0);
            }
          }

          return 1;
        }
      } else if (isUp && altKeySwallowed) {
        // Выделение отменили, пока Alt был зажат: отпускание тоже не отдаём
        altKeySwallowed = false;

        return 1;
      }
    }
  }

  return CallNextHookEx(keyboardHook, nCode, wParam, lParam);
}

HFONT GetBlockFont(int fontSize) {
  for (const auto& entry : blockFontCache) {
    if (entry.first == fontSize) {
      return entry.second;
    }
  }

  HFONT font = CreateTranslationFont(fontSize);

  if (!font) {
    return nullptr;
  }

  blockFontCache.push_back(make_pair(fontSize, font));

  return font;
}

void ClearBlockFonts() {
  for (auto& entry : blockFontCache) {
    if (entry.second) {
      DeleteObject(entry.second);
    }
  }

  blockFontCache.clear();
}

// 32-битный DIB с premultiplied alpha: UpdateLayeredWindow получает
// прозрачные промежутки, полупрозрачные плашки и непрозрачный текст
struct RenderCanvas {
  HDC dc = nullptr;
  HBITMAP bitmap = nullptr;
  HGDIOBJ oldBitmap = nullptr;
  unsigned char* bits = nullptr;
  int width = 0;
  int height = 0;
};

bool CreateRenderCanvas(HDC referenceDC, int width, int height,
                        RenderCanvas& canvas) {
  if (!referenceDC || width <= 0 || height <= 0) {
    return false;
  }

  BITMAPINFO info{};

  info.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
  info.bmiHeader.biWidth = width;
  // Отрицательная высота — строки сверху вниз, как в нашем буфере
  info.bmiHeader.biHeight = -height;
  info.bmiHeader.biPlanes = 1;
  info.bmiHeader.biBitCount = 32;
  info.bmiHeader.biCompression = BI_RGB;

  void* bits = nullptr;

  HBITMAP bitmap =
      CreateDIBSection(referenceDC, &info, DIB_RGB_COLORS, &bits, nullptr, 0);

  if (!bitmap || !bits) {
    if (bitmap) {
      DeleteObject(bitmap);
    }

    return false;
  }

  HDC dc = CreateCompatibleDC(referenceDC);

  if (!dc) {
    DeleteObject(bitmap);

    return false;
  }

  HGDIOBJ oldBitmap = SelectObject(dc, bitmap);

  memset(bits, 0, static_cast<size_t>(width) * height * 4);

  canvas.dc = dc;
  canvas.bitmap = bitmap;
  canvas.oldBitmap = oldBitmap;
  canvas.bits = static_cast<unsigned char*>(bits);
  canvas.width = width;
  canvas.height = height;

  return true;
}

void DestroyRenderCanvas(RenderCanvas& canvas) {
  if (canvas.dc) {
    if (canvas.oldBitmap) {
      SelectObject(canvas.dc, canvas.oldBitmap);
    }

    DeleteDC(canvas.dc);
  }

  if (canvas.bitmap) {
    DeleteObject(canvas.bitmap);
  }

  canvas = RenderCanvas();
}

// Источник premultiplied: цвет уже умножен на alpha
void BlendCanvasPixel(RenderCanvas& canvas, int x, int y, COLORREF color,
                      int alpha) {
  if (!canvas.bits || alpha <= 0 || x < 0 || y < 0 || x >= canvas.width ||
      y >= canvas.height) {
    return;
  }

  if (alpha > 255) {
    alpha = 255;
  }

  int inverse = 255 - alpha;

  unsigned char* pixel =
      canvas.bits + (static_cast<size_t>(y) * canvas.width + x) * 4;

  int r = GetRValue(color);
  int g = GetGValue(color);
  int b = GetBValue(color);

  pixel[0] = static_cast<unsigned char>((b * alpha + pixel[0] * inverse) / 255);
  pixel[1] = static_cast<unsigned char>((g * alpha + pixel[1] * inverse) / 255);
  pixel[2] = static_cast<unsigned char>((r * alpha + pixel[2] * inverse) / 255);
  pixel[3] =
      static_cast<unsigned char>(alpha + (pixel[3] * inverse + 127) / 255);
}

double RoundedRectCoverage(int x, int y, int left, int top, int right,
                           int bottom, int radius) {
  double px = x + 0.5;
  double py = y + 0.5;

  double corner = max(0, radius);
  double dx = 0.0;
  double dy = 0.0;

  if (px < left + corner) {
    dx = left + corner - px;
  } else if (px > right - corner) {
    dx = px - (right - corner);
  }

  if (py < top + corner) {
    dy = top + corner - py;
  } else if (py > bottom - corner) {
    dy = py - (bottom - corner);
  }

  if (dx <= 0.0 && dy <= 0.0) {
    return 1.0;
  }

  double distance = sqrt(dx * dx + dy * dy);

  // Мягкий край в один пиксель: углы не выглядят рваными
  double coverage = corner + 0.5 - distance;

  return Clamp01(coverage);
}

void FillRoundedPlate(RenderCanvas& canvas, int left, int top, int right,
                      int bottom, COLORREF color) {
  if (!canvas.bits || right <= left || bottom <= top) {
    return;
  }

  for (int y = top; y < bottom; ++y) {
    for (int x = left; x < right; ++x) {
      double coverage =
          RoundedRectCoverage(x, y, left, top, right, bottom, kPlateRadius);

      if (coverage <= 0.0) {
        continue;
      }

      int alpha = static_cast<int>(kPlateAlpha * coverage + 0.5);

      BlendCanvasPixel(canvas, x, y, color, alpha);
    }
  }
}

// Текст рисуем в чёрно-белую маску и переносим на холст по яркости:
// так буквы остаются непрозрачными, а сглаживание — плавным
void DrawLineText(RenderCanvas& canvas, HDC maskDC, int textWidth,
                  int textHeight, const wstring& line, int lineLeft,
                  int lineTop, int clipRight, COLORREF textColor) {
  int maskWidth = textWidth + 8;
  // Высота ячейки шрифта, а не fontSize: иначе нижние части букв
  // (у, р, д) обрезаются самой маской
  int maskHeight = textHeight + 8;

  if (!maskDC || maskWidth <= 0 || maskHeight <= 0) {
    return;
  }

  BITMAPINFO info{};

  info.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
  info.bmiHeader.biWidth = maskWidth;
  info.bmiHeader.biHeight = -maskHeight;
  info.bmiHeader.biPlanes = 1;
  info.bmiHeader.biBitCount = 32;
  info.bmiHeader.biCompression = BI_RGB;

  void* maskBits = nullptr;

  HBITMAP maskBitmap =
      CreateDIBSection(canvas.dc, &info, DIB_RGB_COLORS, &maskBits, nullptr, 0);

  if (!maskBitmap || !maskBits) {
    if (maskBitmap) {
      DeleteObject(maskBitmap);
    }

    return;
  }

  HGDIOBJ oldBitmap = SelectObject(maskDC, maskBitmap);

  memset(maskBits, 0, static_cast<size_t>(maskWidth) * maskHeight * 4);

  SetBkMode(maskDC, OPAQUE);
  SetBkColor(maskDC, RGB(0, 0, 0));
  SetTextColor(maskDC, RGB(255, 255, 255));

  ExtTextOutW(maskDC, 4, 4, 0, nullptr, line.c_str(),
              static_cast<UINT>(line.size()), nullptr);

  // GDI может копить команды: перед чтением пикселей сбрасываем их
  GdiFlush();

  unsigned char* source = static_cast<unsigned char*>(maskBits);

  for (int y = 0; y < maskHeight; ++y) {
    for (int x = 0; x < maskWidth; ++x) {
      unsigned char* pixel =
          source + (static_cast<size_t>(y) * maskWidth + x) * 4;

      int coverage = max(pixel[0], max(pixel[1], pixel[2]));

      if (coverage <= 0) {
        continue;
      }

      int destinationX = lineLeft - 4 + x;

      // Горизонтальная граница блока важнее фактической ширины строки:
      // длинный токен без пробелов не должен залезать в соседнюю колонку
      if (destinationX >= clipRight) {
        continue;
      }

      BlendCanvasPixel(canvas, destinationX, lineTop - 4 + y, textColor,
                       coverage);
    }
  }

  SelectObject(maskDC, oldBitmap);

  DeleteObject(maskBitmap);
}

// Строка с уже посчитанной плашкой; нужна, чтобы нарисовать все плашки
// до текста и слить плотные строки в одну общую плашку
struct PlateLine {
  size_t lineIndex = 0;
  int visibleWidth = 0;
  int clipRight = 0;
  int lineTop = 0;
  int plateLeft = 0;
  int plateRight = 0;
  int plateTop = 0;
  int plateBottom = 0;
};

void RenderTranslationBlocks(RenderCanvas& canvas,
                             const vector<TranslationBlock>& blocks) {
  HDC maskDC = CreateCompatibleDC(canvas.dc);

  if (!maskDC) {
    return;
  }

  for (const TranslationBlock& block : blocks) {
    HFONT font = GetBlockFont(block.fontSize);

    if (!font) {
      continue;
    }

    HGDIOBJ oldFont = SelectObject(maskDC, font);

    // Вертикальные метрики шрифта: при CreateFontW(-fontSize) GDI делает
    // tmHeight - tmInternalLeading == fontSize, но сами буквы начинаются
    // ниже верха ячейки. Плашка должна стоять по em-боксу, а не по lineTop
    TEXTMETRICW metrics{};

    bool hasMetrics = GetTextMetricsW(maskDC, &metrics) != FALSE;

    int internalLeading =
        hasMetrics ? static_cast<int>(metrics.tmInternalLeading) : 0;

    int textHeight =
        hasMetrics ? static_cast<int>(metrics.tmHeight) : block.fontSize;

    vector<PlateLine> plateLines;

    for (size_t k = 0; k < block.lines.size() && k < block.lineTops.size();
         ++k) {
      const wstring& line = block.lines[k];

      if (line.empty()) {
        continue;
      }

      int textWidth = MeasureLineWidth(maskDC, line);

      if (textWidth <= 0) {
        continue;
      }

      // Старое поведение: строка не выходит за правую границу блока
      int visibleWidth = textWidth;

      int clipRight = canvas.width;

      if (block.right > block.left) {
        int blockWidth = block.right - block.left;

        visibleWidth = min(visibleWidth, blockWidth);

        clipRight = min(clipRight, block.right);
      }

      if (visibleWidth <= 0) {
        continue;
      }

      PlateLine plate;

      plate.lineIndex = k;

      plate.visibleWidth = visibleWidth;

      plate.clipRight = clipRight;

      plate.lineTop = block.lineTops[k];

      plate.plateLeft = max(0, block.left - kPlatePadX);

      plate.plateRight =
          min(canvas.width, block.left + visibleWidth + kPlatePadX);

      plate.plateTop =
          max(0, plate.lineTop + internalLeading - kPlatePadY);

      plate.plateBottom =
          min(canvas.height, plate.lineTop + textHeight + kPlatePadY);

      if (plate.plateRight > plate.plateLeft &&
          plate.plateBottom > plate.plateTop) {
        plateLines.push_back(plate);
      }
    }

    // Плотные строки (и мелкий текст) получают одну общую плашку:
    // отдельные плашки касались бы друг друга и резали буквы
    // Мелкий текст сливаем в одну плашку на весь блок: отдельные
    // мини-плашки в этом размере только дробят картинку
    bool mergeWholeBlock = block.fontSize <= kSmallTextMergeFontSize;

    size_t first = 0;

    while (first < plateLines.size()) {
      size_t last = first;

      int groupLeft = plateLines[first].plateLeft;

      int groupRight = plateLines[first].plateRight;

      int groupTop = plateLines[first].plateTop;

      int groupBottom = plateLines[first].plateBottom;

      while (last + 1 < plateLines.size()) {
        const PlateLine& next = plateLines[last + 1];

        // Между раздельными плашками должен остаться зазор
        if (!mergeWholeBlock && next.plateTop - groupBottom >= kPlateGap) {
          break;
        }

        ++last;

        groupLeft = min(groupLeft, next.plateLeft);

        groupRight = max(groupRight, next.plateRight);

        groupTop = min(groupTop, next.plateTop);

        groupBottom = max(groupBottom, next.plateBottom);
      }

      FillRoundedPlate(canvas, groupLeft, groupTop, groupRight, groupBottom,
                       block.plateColor);

      first = last + 1;
    }

    // Текст рисуется поверх всех плашек блока
    for (const PlateLine& plate : plateLines) {
      DrawLineText(canvas, maskDC, plate.visibleWidth, textHeight,
                   block.lines[plate.lineIndex], block.left, plate.lineTop,
                   plate.clipRight, block.textColor);
    }

    SelectObject(maskDC, oldFont);
  }

  DeleteDC(maskDC);
}

// Старый одноблочный показ: белое окно и красный текст
void PaintLegacyTranslation(HDC hdc, int width, int height) {
  if (!hdc || width <= 0 || height <= 0) {
    return;
  }

  RECT rect{0, 0, width, height};

  FillRect(hdc, &rect, static_cast<HBRUSH>(GetStockObject(WHITE_BRUSH)));

  SetBkMode(hdc, TRANSPARENT);

  SetTextColor(hdc, RGB(255, 0, 0));

  InflateRect(&rect, -4, -4);

  int availableWidth = rect.right - rect.left;

  int availableHeight = rect.bottom - rect.top;

  if (availableWidth < 1 || availableHeight < 1) {
    return;
  }

  // Подбор кегля дорогой: кэшируем результат, пока текст и размер не менялись
  if (!cachedFont || cachedFontText != translationText ||
      cachedFontWidth != availableWidth ||
      cachedFontHeight != availableHeight) {
    if (cachedFont) {
      DeleteObject(cachedFont);

      cachedFont = nullptr;
    }

    int fontSize = 8;

    for (int size = 64; size >= 8; --size) {
      HFONT testFont = CreateFontW(
          -size, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
          OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, ANTIALIASED_QUALITY,
          DEFAULT_PITCH | FF_DONTCARE, L"Segoe UI");

      if (!testFont) {
        continue;
      }

      HGDIOBJ oldFont = SelectObject(hdc, testFont);

      RECT measureRect = rect;

      DrawTextW(hdc, translationText.c_str(), -1, &measureRect,
                DT_LEFT | DT_TOP | DT_WORDBREAK | DT_NOPREFIX |
                    DT_EDITCONTROL | DT_CALCRECT);

      SelectObject(hdc, oldFont);

      int textHeight = measureRect.bottom - measureRect.top;

      if (textHeight <= availableHeight) {
        cachedFont = testFont;

        fontSize = size;

        break;
      }

      DeleteObject(testFont);
    }

    if (!cachedFont) {
      cachedFont = CreateFontW(
          -fontSize, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE, DEFAULT_CHARSET,
          OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, ANTIALIASED_QUALITY,
          DEFAULT_PITCH | FF_DONTCARE, L"Segoe UI");
    }

    cachedFontText = translationText;
    cachedFontWidth = availableWidth;
    cachedFontHeight = availableHeight;
  }

  if (cachedFont) {
    HGDIOBJ oldFont = SelectObject(hdc, cachedFont);

    DrawTextW(hdc, translationText.c_str(), -1, &rect,
              DT_LEFT | DT_TOP | DT_WORDBREAK | DT_NOPREFIX |
                  DT_EDITCONTROL);

    SelectObject(hdc, oldFont);
  }
}

void ApplyUniformCanvasAlpha(RenderCanvas& canvas, int alpha) {
  if (!canvas.bits) {
    return;
  }

  if (alpha < 0) {
    alpha = 0;
  }

  if (alpha > 255) {
    alpha = 255;
  }

  size_t pixels = static_cast<size_t>(canvas.width) * canvas.height;

  for (size_t i = 0; i < pixels; ++i) {
    unsigned char* pixel = canvas.bits + i * 4;

    pixel[0] = static_cast<unsigned char>(pixel[0] * alpha / 255);
    pixel[1] = static_cast<unsigned char>(pixel[1] * alpha / 255);
    pixel[2] = static_cast<unsigned char>(pixel[2] * alpha / 255);
    pixel[3] = static_cast<unsigned char>(alpha);
  }
}

bool RenderTranslationLayer(const vector<TranslationBlock>& blocks,
                            int x, int y, int width, int height) {
  if (!translationWindow || width <= 0 || height <= 0) {
    return false;
  }

  HDC screenDC = GetDC(nullptr);

  if (!screenDC) {
    return false;
  }

  RenderCanvas canvas;

  if (!CreateRenderCanvas(screenDC, width, height, canvas)) {
    ReleaseDC(nullptr, screenDC);

    return false;
  }

  if (!blocks.empty()) {
    RenderTranslationBlocks(canvas, blocks);
  } else {
    PaintLegacyTranslation(canvas.dc, width, height);

    // Пиксели читаем сами: команды GDI должны быть уже выполнены
    GdiFlush();

    // Старый режим был равномерно полупрозрачным вместе с текстом
    ApplyUniformCanvasAlpha(canvas, 205);
  }

  POINT destination{x, y};

  SIZE size{width, height};

  POINT source{0, 0};

  BLENDFUNCTION blend{};
  blend.BlendOp = AC_SRC_OVER;
  blend.SourceConstantAlpha = 255;
  blend.AlphaFormat = AC_SRC_ALPHA;

  // Старый режим рисуется GDI: перед чтением холста сбрасываем команды
  GdiFlush();

  BOOL updated =
      UpdateLayeredWindow(translationWindow, screenDC, &destination, &size,
                          canvas.dc, &source, 0, &blend, ULW_ALPHA);

  DestroyRenderCanvas(canvas);

  ReleaseDC(nullptr, screenDC);

  if (!updated) {
    return false;
  }

  ShowWindow(translationWindow, SW_SHOWNOACTIVATE);

  // Игра в Borderless — тоже topmost-окно: без явного подъёма окно перевода
  // остаётся под ней. SWP_NOACTIVATE не забирает фокус у игры.
  SetWindowPos(translationWindow, HWND_TOPMOST, 0, 0, 0, 0,
               SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE | SWP_SHOWWINDOW);

  return true;
}

LRESULT CALLBACK TranslationWindowProc(HWND hwnd, UINT message, WPARAM wParam,
                                       LPARAM lParam) {
  switch (message) {
    case WM_ERASEBKGND:

      // Содержимое окна перевода задаёт UpdateLayeredWindow
      return 1;

    case WM_PAINT: {
      PAINTSTRUCT ps{};

      BeginPaint(hwnd, &ps);

      // Содержимое layered-окна задаёт UpdateLayeredWindow; здесь только
      // подтверждаем, что область больше не «грязная»
      EndPaint(hwnd, &ps);

      return 0;
    }

    case WM_CLOSE:

      ShowWindow(hwnd, SW_HIDE);

      return 0;

    case WM_DESTROY:

      if (cachedFont) {
        DeleteObject(cachedFont);

        cachedFont = nullptr;
      }

      cachedFontText.clear();

      ClearBlockFonts();

      return 0;
  }

  return DefWindowProc(hwnd, message, wParam, lParam);
}

void ShowTranslationWindow(const vector<TranslationBlock>& blocks,
                           const string& text, int x, int y, int width,
                           int height) {
  translationBlocks = blocks;

  if (translationBlocks.empty()) {
    translationText = Utf8ToWide(text);
  } else {
    translationText.clear();

    // Блочный режим не использует шрифт старого одноблочного показа
    if (cachedFont) {
      DeleteObject(cachedFont);

      cachedFont = nullptr;
    }

    cachedFontText.clear();
  }

  if ((translationBlocks.empty() && translationText.empty()) ||
      !translationWindow) {
    return;
  }

  if (!RenderTranslationLayer(translationBlocks, x, y, width, height)) {
    // Не оставляем на экране прошлый перевод на старом месте
    HideTranslationWindow();

    ShowTrayBalloon(L"ScreenTranslator", L"Не удалось отрисовать перевод");
  }
}

void StartPipeline(int x, int y, int width, int height) {
  if (busy) {
    return;
  }

  SelectionJob* job = new SelectionJob();

  job->x = x;
  job->y = y;
  job->width = width;
  job->height = height;

  busy = true;

  HANDLE thread = CreateThread(nullptr, 0, PipelineThread, job, 0, nullptr);

  if (!thread) {
    delete job;

    busy = false;

    ShowTrayBalloon(L"ScreenTranslator",
                    L"Не удалось запустить обработку области");

    return;
  }

  pipelineThread = thread;
}

LRESULT CALLBACK WindowProc(HWND hwnd, UINT message, WPARAM wParam,
                            LPARAM lParam) {
  // Проводник перезапустился — возвращаем иконку в трей
  if (taskbarCreatedMessage != 0 && message == taskbarCreatedMessage) {
    trayIconAdded = false;

    if (!AddTrayIcon()) {
      SetTimer(hwnd, IDT_TRAY_RETRY, kTrayRetryIntervalMs, nullptr);
    }

    return 0;
  }

  switch (message) {
    case WM_ERASEBKGND:

      return 1;

    case WM_PAINT: {
      PAINTSTRUCT ps{};

      HDC hdc = BeginPaint(hwnd, &ps);

      RECT rect{};

      GetClientRect(hwnd, &rect);

      FillRect(hdc, &rect, static_cast<HBRUSH>(GetStockObject(BLACK_BRUSH)));

      DrawSelection(hdc);

      EndPaint(hwnd, &ps);

      return 0;
    }

    case WM_DISPLAYCHANGE: {
      // Сменилось разрешение или набор мониторов — пересчитываем виртуальный экран
      UpdateScreenMetrics();

      HideTranslationWindow();

      SetWindowPos(hwnd, HWND_TOPMOST, screenLeft, screenTop, screenWidth,
                   screenHeight, SWP_NOACTIVATE);

      InvalidateRect(hwnd, nullptr, TRUE);

      return 0;
    }

    case WM_FINISH_SELECTION: {
      KillTimer(hwnd, IDT_SELECTION_GUARD);

      ReleaseCapture();

      ShowWindow(hwnd, SW_HIDE);

      RestoreClipCursorAfterSelection();

      // Скрытие layered-окна асинхронно: ждём, чтобы оверлей не попал в снимок
      FlushComposition();

      int left = min(startPoint.x, currentPoint.x);
      int top = min(startPoint.y, currentPoint.y);
      int right = max(startPoint.x, currentPoint.x);
      int bottom = max(startPoint.y, currentPoint.y);

      left = max(left, screenLeft);
      top = max(top, screenTop);
      right = min(right, screenLeft + screenWidth);
      bottom = min(bottom, screenTop + screenHeight);

      int width = right - left;
      int height = bottom - top;

      if (width > 5 && height > 5) {
        StartPipeline(left, top, width, height);
      }

      return 0;
    }

    case WM_PIPELINE_DONE: {
      auto* result = reinterpret_cast<PipelineResult*>(lParam);

      busy = false;

      if (result) {
        if (result->ok) {
          ShowTranslationWindow(result->blocks, result->text, result->x,
                                result->y, result->width, result->height);
        } else {
          ShowTrayBalloon(L"ScreenTranslator",
                          result->error.empty() ? L"Не удалось перевести текст"
                                                : result->error);
        }

        delete result;
      }

      // Поток завершился сразу после PostMessage: закрываем его handle
      if (pipelineThread) {
        CloseHandle(pipelineThread);

        pipelineThread = nullptr;
      }

      return 0;
    }

    case WM_TIMER:

      if (wParam == IDT_SELECTION_GUARD) {
        if (selecting) {
          // Игра может заново вернуть свой 3x3-захват курсора
          ClipCursor(nullptr);
        } else {
          KillTimer(hwnd, IDT_SELECTION_GUARD);
        }

        return 0;
      }

      if (wParam == IDT_TRAY_RETRY) {
        if (AddTrayIcon()) {
          KillTimer(hwnd, IDT_TRAY_RETRY);

          trayRetryCount = 0;
        } else {
          ++trayRetryCount;

          if (trayRetryCount >= kTrayRetryMax) {
            // Иконки нет — выхода из программы тоже не будет, честно закрываемся
            KillTimer(hwnd, IDT_TRAY_RETRY);

            MessageBoxW(nullptr,
                        L"Не удалось добавить иконку в системный трей. "
                        L"Программа будет закрыта.",
                        L"ScreenTranslator", MB_ICONWARNING | MB_OK);

            DestroyWindow(hwnd);
          }
        }

        return 0;
      }

      break;

    case WM_TRAYICON: {
      // С NOTIFYICON_VERSION_4 событие лежит в LOWORD(lParam)
      WORD event = LOWORD(lParam);

      if (event == WM_RBUTTONUP || event == WM_CONTEXTMENU) {
        POINT point{};

        GetCursorPos(&point);

        HMENU menu = CreatePopupMenu();

        if (menu) {
          AppendMenuW(menu, MF_STRING, ID_TRAY_EXIT, L"Выход");

          SetForegroundWindow(hwnd);

          TrackPopupMenu(menu, TPM_RIGHTBUTTON | TPM_BOTTOMALIGN, point.x,
                         point.y, 0, hwnd, nullptr);

          // Без этого меню может «залипнуть» при клике мимо
          PostMessage(hwnd, WM_NULL, 0, 0);

          DestroyMenu(menu);
        }
      }

      return 0;
    }

    case WM_COMMAND:

      if (LOWORD(wParam) == ID_TRAY_EXIT) {
        RemoveTrayIcon();

        DestroyWindow(hwnd);

        return 0;
      }

      break;

    case WM_DESTROY:
      if (hwnd == overlay) {
        overlay = nullptr;

        PostQuitMessage(0);
      }

      return 0;
  }

  return DefWindowProc(hwnd, message, wParam, lParam);
}

int main() {
  SetProcessDPIAware();

  UpdateScreenMetrics();

  InitializePaths();

  LoadConfig();

  taskbarCreatedMessage = RegisterWindowMessageW(L"TaskbarCreated");

  HINSTANCE instance = GetModuleHandle(nullptr);

  WNDCLASS wc{};

  wc.lpfnWndProc = WindowProc;
  wc.hInstance = instance;
  wc.lpszClassName = L"ScreenTranslatorOverlay";
  wc.hCursor = LoadCursor(nullptr, IDC_CROSS);
  wc.hbrBackground = static_cast<HBRUSH>(GetStockObject(BLACK_BRUSH));

  if (!RegisterClass(&wc)) {
    return 1;
  }

  WNDCLASS translationClass{};

  translationClass.lpfnWndProc = TranslationWindowProc;
  translationClass.hInstance = instance;
  translationClass.lpszClassName = L"ScreenTranslatorTranslation";
  translationClass.hCursor = LoadCursor(nullptr, IDC_ARROW);
  translationClass.hbrBackground =
      static_cast<HBRUSH>(GetStockObject(WHITE_BRUSH));

  if (!RegisterClass(&translationClass)) {
    return 1;
  }

  overlay = CreateWindowEx(
      WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_LAYERED | WS_EX_NOACTIVATE,
      wc.lpszClassName, L"Screen Translator", WS_POPUP, screenLeft, screenTop,
      screenWidth, screenHeight, nullptr, nullptr, instance, nullptr);

  if (!overlay) {
    return 1;
  }

  translationWindow = CreateWindowEx(
      WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_LAYERED | WS_EX_NOACTIVATE,
      L"ScreenTranslatorTranslation", L"Перевод", WS_POPUP, 0, 0, 300, 200,
      nullptr, nullptr, instance, nullptr);

  if (!translationWindow) {
    DestroyWindow(overlay);

    return 1;
  }

  // Окно перевода рисует себя через UpdateLayeredWindow с per-pixel alpha;
  // SetLayeredWindowAttributes здесь нельзя — он переключит режим прозрачности
  SetLayeredWindowAttributes(overlay, 0, 150, LWA_ALPHA);

  mouseHook = SetWindowsHookEx(WH_MOUSE_LL, MouseProc, instance, 0);

  if (!mouseHook) {
    MessageBoxW(nullptr, L"Не удалось установить перехватчик мыши.",
                L"ScreenTranslator", MB_ICONERROR | MB_OK);

    DestroyWindow(translationWindow);
    DestroyWindow(overlay);

    return 1;
  }

  keyboardHook = SetWindowsHookEx(WH_KEYBOARD_LL, KeyboardProc, instance, 0);

  if (!keyboardHook) {
    MessageBoxW(nullptr, L"Не удалось установить перехватчик клавиатуры.",
                L"ScreenTranslator", MB_ICONERROR | MB_OK);

    UnhookWindowsHookEx(mouseHook);
    mouseHook = nullptr;

    DestroyWindow(translationWindow);
    DestroyWindow(overlay);

    return 1;
  }

  if (!AddTrayIcon()) {
    SetTimer(overlay, IDT_TRAY_RETRY, kTrayRetryIntervalMs, nullptr);
  }

  if (tesseractPath.empty()) {
    ShowTrayBalloon(L"ScreenTranslator",
                    L"Не найден tesseract.exe: распознавание не работает");
  }

  if (!appConfig.useGigaChat) {
    ShowTrayBalloon(L"ScreenTranslator",
                    L"GigaChat не настроен: перевод через MyMemory. "
                    L"Ключ: %APPDATA%\\ScreenTranslator\\config.ini");
  }

  MSG msg{};

  while (GetMessage(&msg, nullptr, 0, 0) > 0) {
    TranslateMessage(&msg);

    DispatchMessage(&msg);
  }

  // Поток конвейера пишет в глобальные данные: даём ему 5 секунд, а если он
  // всё ещё внутри OCR/HTTP — завершаем процесс сразу, не разрушая данные
  // у него под руками (ExitProcess не запускает статические деструкторы)
  if (pipelineThread) {
    DWORD waitResult = WaitForSingleObject(pipelineThread, 5000);

    if (waitResult == WAIT_TIMEOUT) {
      ExitProcess(0);
    }

    CloseHandle(pipelineThread);

    pipelineThread = nullptr;
  }

  if (keyboardHook) {
    UnhookWindowsHookEx(keyboardHook);

    keyboardHook = nullptr;
  }

  if (mouseHook) {
    UnhookWindowsHookEx(mouseHook);

    mouseHook = nullptr;
  }

  RemoveTrayIcon();

  if (trayIconHandle) {
    DestroyIcon(trayIconHandle);

    trayIconHandle = nullptr;
  }

  DeleteFileW(selectionBmpPath.c_str());
  DeleteFileW(ocrResultPath.c_str());

  if (translationWindow) {
    DestroyWindow(translationWindow);

    translationWindow = nullptr;
  }

  if (overlay) {
    DestroyWindow(overlay);

    overlay = nullptr;
  }

  return 0;
}
