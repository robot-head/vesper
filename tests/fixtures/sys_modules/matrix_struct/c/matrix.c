// A C struct with a two-dimensional array, read and written through a pointer.
#include <stdint.h>

struct Mat {
    float m[2][2];
    uint8_t bytes[3][2];
};

float mat_trace(const struct Mat *p) { return p->m[0][0] + p->m[1][1]; }

void mat_fill(struct Mat *p) {
    p->m[0][0] = 3.0f;
    p->m[1][1] = 4.0f;
    p->bytes[2][1] = 9;
}
