// OS services for the SH7 process-local code image. Layout, relocation,
// signature validation and ownership live in Vesper.
#ifndef _WIN32
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sys/mman.h>
#include <unistd.h>
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

uint64_t vesper_image_page(void) {
#ifdef _WIN32
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return info.dwPageSize;
#else
    long page = sysconf(_SC_PAGESIZE);
    return page > 0 ? (uint64_t)page : 0;
#endif
}

uint64_t vesper_image_reserve(uint64_t size) {
#ifdef _WIN32
    return (uintptr_t)VirtualAlloc(NULL, size, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
#else
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? 0 : (uintptr_t)p;
#endif
}

uint64_t vesper_image_publish(uint64_t base, uint64_t executable,
                              const uint8_t *bytes, uint64_t size) {
    if (!base || !executable || executable > size) return 0;
    void *p = (void *)(uintptr_t)base;
    memcpy(p, bytes, size);
#ifdef _WIN32
    DWORD old;
    if (!VirtualProtect(p, executable, PAGE_EXECUTE_READ, &old)) return 0;
    return FlushInstructionCache(GetCurrentProcess(), p, executable) != 0;
#else
    if (mprotect(p, executable, PROT_READ | PROT_EXEC)) return 0;
    __builtin___clear_cache((char *)p, (char *)p + executable);
    return 1;
#endif
}

void vesper_image_release(uint64_t base, uint64_t size) {
    if (!base) return;
#ifdef _WIN32
    (void)size;
    VirtualFree((void *)(uintptr_t)base, 0, MEM_RELEASE);
#else
    munmap((void *)(uintptr_t)base, size);
#endif
}

uint64_t vesper_image_symbol(const char *name) {
#ifdef _WIN32
    const char *modules[] = { NULL, "ucrtbase.dll", "msvcrt.dll", "kernel32.dll" };
    for (size_t i = 0; i < sizeof modules / sizeof modules[0]; ++i) {
        HMODULE module = GetModuleHandleA(modules[i]);
        if (module) {
            FARPROC address = GetProcAddress(module, name);
            if (address) return (uintptr_t)address;
        }
    }
    return 0;
#else
    return (uintptr_t)dlsym(RTLD_DEFAULT, name);
#endif
}

uint64_t vesper_image_u64(uint64_t entry) {
    return ((uint64_t (*)(void))(uintptr_t)entry)();
}

uint64_t vesper_image_f32(uint64_t entry) {
    float value = ((float (*)(void))(uintptr_t)entry)();
    uint32_t bits;
    memcpy(&bits, &value, sizeof bits);
    return bits;
}

uint64_t vesper_image_f64(uint64_t entry) {
    double value = ((double (*)(void))(uintptr_t)entry)();
    uint64_t bits;
    memcpy(&bits, &value, sizeof bits);
    return bits;
}

uint64_t vesper_image_buffer(uint64_t words) {
    return (uintptr_t)calloc(words, sizeof(uint64_t));
}

void vesper_image_drop_buffer(uint64_t address) {
    free((void *)(uintptr_t)address);
}

void vesper_image_transfer(uint64_t address, uint64_t write_to_host,
                           uint64_t *words, uint64_t count) {
    void *buffer = (void *)(uintptr_t)address;
    size_t size = count * sizeof *words;
    if (write_to_host) memcpy(buffer, words, size);
    else memcpy(words, buffer, size);
}

// Load the LLVM C disassembler only for an explicit assembly listing.
// Ordinary native builds and JIT execution have no LLVM dependency.
#ifdef _WIN32
typedef HMODULE DecoderLibrary;
#define decoder_symbol GetProcAddress
#define decoder_close FreeLibrary
static DecoderLibrary decoder_open(void) {
    return LoadLibraryExA("LLVM-C.dll", NULL, LOAD_LIBRARY_SEARCH_DEFAULT_DIRS);
}
#else
typedef void *DecoderLibrary;
#define decoder_symbol dlsym
#define decoder_close dlclose
static DecoderLibrary decoder_open(void) {
#ifdef __APPLE__
    const char *names[] = { "libLLVM.dylib", "libLTO.dylib" };
#else
    const char *names[] = { "libLLVM.so", "libLLVM-23.so", "libLLVM-22.so",
                            "libLLVM-21.so", "libLLVM-20.so", "libLLVM-19.so",
                            "libLLVM.so.19.1", "libLLVM-18.so", "libLLVM-17.so",
                            "libLLVM-16.so", "libLLVM-15.so" };
#endif
    for (size_t i = 0; i < sizeof names / sizeof names[0]; ++i) {
        void *lib = dlopen(names[i], RTLD_NOW | RTLD_LOCAL);
        if (lib) return lib;
    }
    return NULL;
}
#endif

typedef int (*OperandInfo)(void *, uint64_t, uint64_t, uint64_t, uint64_t, int, void *);
typedef const char *(*SymbolLookup)(void *, uint64_t, uint64_t *, uint64_t, const char **);
typedef void *(*CreateDecoder)(const char *, void *, int, OperandInfo, SymbolLookup);
typedef size_t (*Decode)(void *, uint8_t *, uint64_t, uint64_t, char *, size_t);
typedef void (*Dispose)(void *);
typedef void (*Initialize)(void);
enum { INSTRUCTION_TEXT_LIMIT = 512 };

uint64_t vesper_image_listing(const char *triple, uint8_t *code, uint64_t size,
                              char *text, uint64_t capacity) {
    DecoderLibrary lib = decoder_open();
    if (!lib) return 0;
    uint64_t written = 0;
    CreateDecoder create = (CreateDecoder)decoder_symbol(lib, "LLVMCreateDisasm");
    Decode decode = (Decode)decoder_symbol(lib, "LLVMDisasmInstruction");
    Dispose dispose = (Dispose)decoder_symbol(lib, "LLVMDisasmDispose");
    if (!create || !decode || !dispose) goto done;
#if defined(__aarch64__) || defined(_M_ARM64)
#define IMAGE_TARGET "LLVMInitializeAArch64"
#else
#define IMAGE_TARGET "LLVMInitializeX86"
#endif
    const char *names[] = { IMAGE_TARGET "TargetInfo", IMAGE_TARGET "Target",
                            IMAGE_TARGET "TargetMC", IMAGE_TARGET "Disassembler" };
    for (size_t i = 0; i < sizeof names / sizeof names[0]; ++i) {
        Initialize init = (Initialize)decoder_symbol(lib, names[i]);
        if (!init) goto done;
        init();
    }
    void *decoder = create(triple, NULL, 0, NULL, NULL);
    if (!decoder) goto done;
    for (uint64_t at = 0; at < size;) {
        char line[INSTRUCTION_TEXT_LIMIT] = {0};
        size_t width = decode(decoder, code + at, size - at, at, line, sizeof line);
        size_t length = strlen(line);
        if (!width || width > size - at || !length || length >= capacity - written) {
            written = 0;
            break;
        }
        memcpy(text + written, line, length);
        written += length;
        text[written++] = '\n';
        at += width;
    }
    dispose(decoder);
done:
    decoder_close(lib);
    return written;
}
