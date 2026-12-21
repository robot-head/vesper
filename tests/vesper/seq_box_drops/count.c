// The linker wraps only calls from the guest object. Track live blocks
// across realloc so a balanced count cannot hide a duplicate release.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_LIVE = 256 };
static void *live[MAX_LIVE];
static size_t allocated;
static size_t grown;
static size_t released;

#ifdef CHECK_BOX_ORDER
// Each scalar Box payload is its own zeroed word. Only drop_order.ves
// relies on the shape of these allocations.
static const uint64_t order[] = {
    9, 8, 7, 6, 5,  // truncate
    2, 11,          // successful and rejected try_set
    4, 3, 10, 1,    // clear
    13, 12,         // scope exit
};
static size_t observed;
static int is_box[MAX_LIVE];
#endif

extern void *__real_malloc(size_t);
extern void *__real_calloc(size_t, size_t);
extern void *__real_realloc(void *, size_t);
extern void __real_free(void *);
extern int __real_main(int, char **);

static size_t slot(void *ptr) {
    for (size_t i = 0; i < MAX_LIVE; ++i) {
        if (live[i] == ptr) return i;
    }
    abort();
}

static void *remember(void *ptr) {
    if (!ptr) abort();
    live[slot(NULL)] = ptr;
    ++allocated;
    return ptr;
}

void *__wrap_malloc(size_t size) { return remember(__real_malloc(size)); }

void *__wrap_calloc(size_t count, size_t size) {
    void *ptr = remember(__real_calloc(count, size));
#ifdef CHECK_BOX_ORDER
    is_box[slot(ptr)] = count == 1 && size == sizeof(uint64_t);
#endif
    return ptr;
}

void *__wrap_realloc(void *ptr, size_t size) {
    if (!ptr) return remember(__real_realloc(NULL, size));
    size_t i = slot(ptr);
    void *next = __real_realloc(ptr, size);
    if (!next) abort();
    live[i] = next;
    ++grown;
    return next;
}

void __wrap_free(void *ptr) {
    if (!ptr) return;
    size_t i = slot(ptr);
#ifdef CHECK_BOX_ORDER
    if (is_box[i]) {
        uint64_t payload;
        memcpy(&payload, ptr, sizeof(payload));
        if (observed >= sizeof(order) / sizeof(*order) || order[observed] != payload) abort();
        ++observed;
        is_box[i] = 0;
    }
#endif
    live[i] = NULL;
    ++released;
    __real_free(ptr);
}

int __wrap_main(int argc, char **argv) {
    int result = __real_main(argc, argv);
    fprintf(stderr, "allocated=%zu reallocated=%zu freed=%zu\n", allocated, grown, released);
    if (!allocated || allocated != released) abort();
#ifdef CHECK_BOX_ORDER
    if (observed != sizeof(order) / sizeof(*order)) abort();
#endif
    return result;
}
