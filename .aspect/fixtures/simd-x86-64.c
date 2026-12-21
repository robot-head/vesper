/* Scalar oracle for the x86-64 Baseline128 scanner: the Linux object's C ABI
 * and, given the Windows x64 machine code as a file, that ABI too.
 *
 * usage: scanner-x86-64 <windows-code-file>
 */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern uint64_t vesper_simd_scan_baseline128_v1(
    const uint8_t *input, uint64_t length, uint8_t delimiter, uint8_t *xor_out);

typedef uint64_t (*scan_fn)(const uint8_t *input, uint64_t length, uint8_t delimiter,
                            uint8_t *xor_out);
typedef uint64_t(__attribute__((ms_abi)) * windows_scan_fn)(const uint8_t *input, uint64_t length,
                                                            uint8_t delimiter, uint8_t *xor_out);

static windows_scan_fn windows_scan;

static uint64_t call_windows_scan(const uint8_t *input, uint64_t length, uint8_t delimiter,
                                  uint8_t *xor_out) {
    return windows_scan(input, length, delimiter, xor_out);
}

enum {
    MAPPING_PAGES = 3,
    MAX_GUARDED_LENGTH = 97,
    PATTERN_MULTIPLIER = 131,
    PATTERN_OFFSET = 7,
    LONG_INPUT_BYTES = 131120,
    UNALIGNED_OFFSETS = 32,
    CODE_BYTES_LIMIT = 4096,
    PRESERVED_VECTORS = 10,
    VECTOR_BYTES = 16,
    PRESERVED_INPUT_BYTES = 100,
};

struct GuardedPage {
    uint8_t *base;
    uint8_t *page;
};

static struct GuardedPage guarded_page(size_t page_size) {
    void *base = mmap(NULL, MAPPING_PAGES * page_size, PROT_NONE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(EXIT_FAILURE);
    }
    uint8_t *page = (uint8_t *)base + page_size;
    if (mprotect(page, page_size, PROT_READ | PROT_WRITE) != 0) {
        perror("mprotect");
        exit(EXIT_FAILURE);
    }
    return (struct GuardedPage){.base = base, .page = page};
}

static void fill_pattern(uint8_t *data, size_t length) {
    for (size_t i = 0; i < length; ++i) {
        data[i] = (uint8_t)(i * PATTERN_MULTIPLIER + PATTERN_OFFSET);
    }
}

static void check_scan(
    scan_fn scan, const uint8_t *data, size_t length, uint8_t delimiter, uint8_t *output) {
    uint64_t matches = 0;
    uint8_t xor = 0;
    for (size_t i = 0; i < length; ++i) {
        matches += data[i] == delimiter;
        xor ^= data[i];
    }
    *output = (uint8_t)(xor + 1);
    uint64_t actual_matches = scan(data, length, delimiter, output);
    if (actual_matches != matches || *output != xor) {
        fprintf(stderr,
                "length=%zu delimiter=%u expected (%" PRIu64 ", %u), got (%" PRIu64 ", %u)\n",
                length, (unsigned)delimiter, matches, (unsigned)xor,
                actual_matches, (unsigned)*output);
        exit(EXIT_FAILURE);
    }
}

/* The Windows x64 code of `path`, mapped executable. */
static windows_scan_fn load_windows_scan(const char *path, size_t page_size) {
    FILE *file = fopen(path, "rb");
    if (file == NULL || page_size < CODE_BYTES_LIMIT) {
        perror(path);
        exit(EXIT_FAILURE);
    }
    void *code = mmap(NULL, page_size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) {
        perror("mmap");
        exit(EXIT_FAILURE);
    }
    size_t length = fread(code, 1, CODE_BYTES_LIMIT, file);
    if (length == 0 || length == CODE_BYTES_LIMIT || ferror(file) || fclose(file) != 0) {
        fprintf(stderr, "%s: not a scanner's code\n", path);
        exit(EXIT_FAILURE);
    }
    if (mprotect(code, page_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        exit(EXIT_FAILURE);
    }
    return (windows_scan_fn)code;
}

/* The Windows x64 convention preserves xmm6 to xmm15. The call is made by
 * hand: shadow space, 16-byte alignment, arguments in rcx, rdx, r8 and r9;
 * the red zone is skipped and rsp restored from r12, which the callee
 * preserves. */
static void check_preserved_registers(windows_scan_fn scan) {
    uint8_t data[PRESERVED_INPUT_BYTES];
    uint8_t before[PRESERVED_VECTORS][VECTOR_BYTES];
    uint8_t after[PRESERVED_VECTORS][VECTOR_BYTES];
    uint8_t xor = 1;
    uint64_t matches;
    memset(data, PATTERN_OFFSET, sizeof data);
    for (size_t i = 0; i < PRESERVED_VECTORS; ++i) {
        memset(before[i], (int)i + 1, VECTOR_BYTES);
    }
    register uint64_t rcx __asm__("rcx") = (uintptr_t)data;
    register uint64_t rdx __asm__("rdx") = sizeof data;
    register uint64_t r8 __asm__("r8") = PATTERN_OFFSET;
    register uint64_t r9 __asm__("r9") = (uintptr_t)&xor;
    register const void *source __asm__("rbx") = before;
    register void *saved __asm__("r13") = after;
    register windows_scan_fn entry __asm__("r14") = scan;
    __asm__ volatile(
        "movdqu 0(%[in]), %%xmm6\n\t"
        "movdqu 16(%[in]), %%xmm7\n\t"
        "movdqu 32(%[in]), %%xmm8\n\t"
        "movdqu 48(%[in]), %%xmm9\n\t"
        "movdqu 64(%[in]), %%xmm10\n\t"
        "movdqu 80(%[in]), %%xmm11\n\t"
        "movdqu 96(%[in]), %%xmm12\n\t"
        "movdqu 112(%[in]), %%xmm13\n\t"
        "movdqu 128(%[in]), %%xmm14\n\t"
        "movdqu 144(%[in]), %%xmm15\n\t"
        "mov %%rsp, %%r12\n\t"
        "sub $128, %%rsp\n\t"
        "and $-16, %%rsp\n\t"
        "sub $32, %%rsp\n\t"
        "call *%[entry]\n\t"
        "mov %%r12, %%rsp\n\t"
        "movdqu %%xmm6, 0(%[out])\n\t"
        "movdqu %%xmm7, 16(%[out])\n\t"
        "movdqu %%xmm8, 32(%[out])\n\t"
        "movdqu %%xmm9, 48(%[out])\n\t"
        "movdqu %%xmm10, 64(%[out])\n\t"
        "movdqu %%xmm11, 80(%[out])\n\t"
        "movdqu %%xmm12, 96(%[out])\n\t"
        "movdqu %%xmm13, 112(%[out])\n\t"
        "movdqu %%xmm14, 128(%[out])\n\t"
        "movdqu %%xmm15, 144(%[out])"
        : "=a"(matches), "+r"(rcx), "+r"(rdx), "+r"(r8), "+r"(r9)
        : [in] "r"(source), [out] "r"(saved), [entry] "r"(entry)
        : "r10", "r11", "r12", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
          "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15", "cc", "memory");
    if (matches != sizeof data || xor != 0 || memcmp(before, after, sizeof before) != 0) {
        fputs("Windows x64 scanner: wrong result or xmm6-xmm15 changed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static void check_scanner(scan_fn scan) {
    const long page_query = sysconf(_SC_PAGESIZE);
    if (page_query < MAX_GUARDED_LENGTH || (uintmax_t)page_query > SIZE_MAX / MAPPING_PAGES) {
        fputs("Cannot allocate a guarded input page\n", stderr);
        exit(EXIT_FAILURE);
    }
    const size_t page_size = (size_t)page_query;
    const struct GuardedPage input = guarded_page(page_size);
    const struct GuardedPage output = guarded_page(page_size);
    uint8_t *last_output_byte = output.page + page_size - 1;
    fill_pattern(input.page, page_size);
    if (mprotect(input.page, page_size, PROT_READ) != 0) {
        perror("mprotect");
        exit(EXIT_FAILURE);
    }

    for (size_t length = 0; length <= MAX_GUARDED_LENGTH; ++length) {
        for (unsigned delimiter = 0; delimiter <= UINT8_MAX; ++delimiter) {
            check_scan(scan, input.page, length, (uint8_t)delimiter, output.page);
            /* An empty slice here starts inside the inaccessible page. */
            check_scan(scan, input.page + page_size - length, length,
                       (uint8_t)delimiter, last_output_byte);
        }
    }

    uint8_t *long_input = malloc(LONG_INPUT_BYTES);
    if (long_input == NULL) {
        perror("malloc");
        exit(EXIT_FAILURE);
    }
    fill_pattern(long_input, LONG_INPUT_BYTES);
    const size_t lengths[] = {65535, 65536, 65537, 131089};
    const uint8_t delimiters[] = {0, 7, 255};
    for (size_t offset = 0; offset < UNALIGNED_OFFSETS; ++offset) {
        for (size_t i = 0; i < sizeof(lengths) / sizeof(*lengths); ++i) {
            for (size_t d = 0; d < sizeof(delimiters) / sizeof(*delimiters); ++d) {
                check_scan(scan, long_input + offset, lengths[i], delimiters[d], last_output_byte);
            }
        }
    }
    memset(long_input, PATTERN_OFFSET, LONG_INPUT_BYTES);
    check_scan(scan, long_input, LONG_INPUT_BYTES, PATTERN_OFFSET, output.page);
    free(long_input);
    if (munmap(input.base, MAPPING_PAGES * page_size) != 0 ||
        munmap(output.base, MAPPING_PAGES * page_size) != 0) {
        perror("munmap");
        exit(EXIT_FAILURE);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fputs("usage: scanner-x86-64 <windows-code-file>\n", stderr);
        return EXIT_FAILURE;
    }
    if (!__builtin_cpu_supports("sse3") || !__builtin_cpu_supports("ssse3") ||
        !__builtin_cpu_supports("sse4.1") || !__builtin_cpu_supports("sse4.2")) {
        fputs("Host lacks Baseline128 x86-64 features\n", stderr);
        return EXIT_FAILURE;
    }
    windows_scan = load_windows_scan(argv[1], (size_t)sysconf(_SC_PAGESIZE));
    check_scanner(vesper_simd_scan_baseline128_v1);
    check_scanner(call_windows_scan);
    check_preserved_registers(windows_scan);
    puts("x86-64 SIMD scanner: guard-page and long-input comparisons passed");
    return EXIT_SUCCESS;
}
