/*
 * The loaded scanner of @vesper/simd-host: what the running CPU offers, and an
 * executable mapping of the scanner machine code that @vesper/simd emits.
 * Vesper can neither ask the CPU nor map and call memory as code, so those
 * steps are here. The decisions about them are in src/loaded.ves.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#include <windows.h>
#else
#include <sys/mman.h>
#endif
#if defined(_MSC_VER) && defined(_M_X64)
#include <intrin.h>
#endif
#if defined(__linux__) && defined(__aarch64__)
#include <sys/auxv.h>
#endif

/* CPU features, the bits src/loaded.ves reads. */
#define FEATURE_SSE3 1u
#define FEATURE_SSSE3 2u
#define FEATURE_SSE41 4u
#define FEATURE_SSE42 8u
#define FEATURE_NEON 16u

/* `Target` of @vesper/simd; NO_TARGET has no scanner code. */
#define TARGET_X86_64 0u
#define TARGET_AARCH64 1u
#define TARGET_X86_64_WINDOWS 2u
#define NO_TARGET 3u

#if defined(__x86_64__) && defined(__linux__) && defined(__GLIBC__)
#define HOST_TRIPLE "x86_64-unknown-linux-gnu"
#define HOST_TARGET TARGET_X86_64
#elif defined(__x86_64__) && defined(__linux__)
#define HOST_TRIPLE "x86_64-unknown-linux-musl"
#define HOST_TARGET TARGET_X86_64
#elif defined(__x86_64__) && defined(__APPLE__)
#define HOST_TRIPLE "x86_64-apple-darwin"
#define HOST_TARGET TARGET_X86_64
#elif (defined(_M_X64) || defined(__x86_64__)) && defined(_WIN32)
#define HOST_TRIPLE "x86_64-pc-windows-msvc"
#define HOST_TARGET TARGET_X86_64_WINDOWS
#elif defined(__aarch64__) && defined(__linux__) && defined(__GLIBC__)
#define HOST_TRIPLE "aarch64-unknown-linux-gnu"
#define HOST_TARGET TARGET_AARCH64
#elif defined(__aarch64__) && defined(__linux__)
#define HOST_TRIPLE "aarch64-unknown-linux-musl"
#define HOST_TARGET TARGET_AARCH64
#elif defined(__aarch64__) && defined(__APPLE__)
#define HOST_TRIPLE "aarch64-apple-darwin"
#define HOST_TARGET TARGET_AARCH64
#else
#define HOST_TRIPLE ""
#define HOST_TARGET NO_TARGET
#endif

uint32_t vesper_scanner_code_target(void) { return HOST_TARGET; }

uint32_t vesper_scanner_pointer_bits(void) { return (uint32_t)(sizeof(void *) * 8); }

uint32_t vesper_scanner_features(void) {
  uint32_t features = 0;
#if defined(_MSC_VER) && defined(_M_X64)
  /* CPUID leaf 1, register ECX. */
  int registers[4];
  __cpuid(registers, 1);
  if (registers[2] & (1 << 0)) features |= FEATURE_SSE3;
  if (registers[2] & (1 << 9)) features |= FEATURE_SSSE3;
  if (registers[2] & (1 << 19)) features |= FEATURE_SSE41;
  if (registers[2] & (1 << 20)) features |= FEATURE_SSE42;
#elif defined(__x86_64__)
  __builtin_cpu_init();
  if (__builtin_cpu_supports("sse3")) features |= FEATURE_SSE3;
  if (__builtin_cpu_supports("ssse3")) features |= FEATURE_SSSE3;
  if (__builtin_cpu_supports("sse4.1")) features |= FEATURE_SSE41;
  if (__builtin_cpu_supports("sse4.2")) features |= FEATURE_SSE42;
#elif defined(__aarch64__) && defined(__linux__)
  if (getauxval(AT_HWCAP) & HWCAP_ASIMD) features |= FEATURE_NEON;
#elif defined(__aarch64__)
  features |= FEATURE_NEON;
#endif
  return features;
}

/* The host triple into `out`; answers its length, or 0 if it does not fit. */
size_t vesper_scanner_triple(uint8_t *out, size_t out_len) {
  size_t len = sizeof(HOST_TRIPLE) - 1;
  if (len > out_len) return 0;
  memcpy(out, HOST_TRIPLE, len);
  return len;
}

struct vesper_scanner_image {
  void *code;
  size_t len;
};

static void unmap(void *code, size_t len) {
#if defined(_WIN32)
  (void)len;
  VirtualFree(code, 0, MEM_RELEASE);
#else
  munmap(code, len);
#endif
}

/* Writable first, then executable: the mapping is never both. */
static void *map_code(const uint8_t *code, size_t len) {
#if defined(_WIN32)
  DWORD previous;
  void *mapping = VirtualAlloc(NULL, len, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
  if (!mapping) return NULL;
  memcpy(mapping, code, len);
  if (!VirtualProtect(mapping, len, PAGE_EXECUTE_READ, &previous) ||
      !FlushInstructionCache(GetCurrentProcess(), mapping, len)) {
    unmap(mapping, len);
    return NULL;
  }
#else
  void *mapping = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (mapping == MAP_FAILED) return NULL;
  memcpy(mapping, code, len);
  if (mprotect(mapping, len, PROT_READ | PROT_EXEC) != 0) {
    unmap(mapping, len);
    return NULL;
  }
  __builtin___clear_cache((char *)mapping, (char *)mapping + len);
#endif
  return mapping;
}

/* A mapping of the scanner `code`, or NULL if the system refuses one. */
struct vesper_scanner_image *vesper_scanner_load(const uint8_t *code, size_t len) {
  if (len == 0) return NULL;
  struct vesper_scanner_image *image = malloc(sizeof(*image));
  if (!image) return NULL;
  image->code = map_code(code, len);
  image->len = len;
  if (!image->code) {
    free(image);
    return NULL;
  }
  return image;
}

/* The scanner's C ABI: the delimiter count, with the XOR in `xor_out`. */
typedef uint64_t (*scanner_entry)(const uint8_t *, uint64_t, uint8_t, uint8_t *);

uint64_t vesper_scanner_call(const struct vesper_scanner_image *image, const uint8_t *data,
                             size_t len, uint8_t delimiter, uint8_t *xor_out, size_t xor_len) {
  scanner_entry entry;
  if (xor_len == 0) return 0;
  memcpy(&entry, &image->code, sizeof(entry));
  return entry(data, len, delimiter, xor_out);
}

uint32_t vesper_scanner_unload(struct vesper_scanner_image *image) {
  unmap(image->code, image->len);
  free(image);
  return 0;
}
