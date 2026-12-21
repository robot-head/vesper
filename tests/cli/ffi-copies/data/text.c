#include <stdint.h>

// The second call overwrites both characters of the first result.
const char *narrow(uint64_t value) {
    static char text[3];
    text[0] = (char)value;
    text[1] = value == 40 ? 'a' : 'b';
    return text;
}

const uint16_t *wide(uint64_t value) {
    static uint16_t text[3];
    text[0] = (uint16_t)value;
    text[1] = value == 40 ? 955 : 956;
    return text;
}
