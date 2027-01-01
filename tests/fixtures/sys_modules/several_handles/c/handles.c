// Each close sets its handle's bit, and a second close of one traps.
static int closed = 0;

int open_handle(int number) { return number; }

void close_handle(int handle) {
    int bit = 1 << handle;
    if (closed & bit)
        __builtin_trap();
    closed |= bit;
}

int closed_handles(void) { return closed; }
