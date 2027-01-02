// Linker counters for the single-threaded query probe. Only the test
// object is linked with --wrap. No counters are part of the SQL runtime.
#include <stddef.h>
#include <stdint.h>

static uint64_t requests;

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);

void *__wrap_malloc(size_t size) {
    ++requests;
    return __real_malloc(size);
}

void *__wrap_calloc(size_t count, size_t size) {
    ++requests;
    return __real_calloc(count, size);
}

void *__wrap_realloc(void *ptr, size_t size) {
    ++requests;
    return __real_realloc(ptr, size);
}

uint64_t query_allocations(void) { return requests; }
