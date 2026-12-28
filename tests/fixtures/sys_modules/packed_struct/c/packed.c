#include <stdint.h>

#pragma pack(push, 1)
struct Header { uint8_t tag; uint32_t len; int16_t delta; double scale; };
struct Tail { uint32_t len; uint8_t tag; };
#pragma pack(pop)

uint32_t header_sum(const struct Header *h) {
    return h->len + h->tag + (h->delta == -3) + (h->scale == 2.5);
}

void header_bump(struct Header *h) {
    h->len += 1;
    h->delta -= 1;
}

uint32_t tail_sum(const struct Tail *t) { return t->len + t->tag; }
