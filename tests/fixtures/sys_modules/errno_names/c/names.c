#include <errno.h>

void close_fd(int fd) { (void)fd; }

int fail_code(int code) {
    (void)code;
    errno = EPERM;
    return -1;
}

int fail_word(int word) {
    (void)word;
    errno = EPERM;
    return -1;
}

int fail_open(int raw) {
    (void)raw;
    errno = EPERM;
    return -1;
}
