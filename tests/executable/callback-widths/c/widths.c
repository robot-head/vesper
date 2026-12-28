#include <stdint.h>

typedef int32_t (*Mixed)(int8_t, uint16_t, uint32_t);
typedef uint32_t (*Unsigned)(uint32_t);
typedef int8_t (*Byte)(uint8_t);

/* Each result is widened to 64 bits here, so a callback that leaves the upper
   bits of its register wrong changes the answer. */
int64_t widths_mixed(Mixed f, int8_t a, uint16_t b, uint32_t c) { return f(a, b, c); }

uint64_t widths_unsigned(Unsigned f, uint32_t x) { return f(x); }

int64_t widths_byte(Byte f, uint8_t x) { return f(x); }
