/* Exercise the compiler's interrupted-link cleanup in its own process group. */
#define _POSIX_C_SOURCE 200809L
#include <sched.h>
#include <signal.h>
#include <unistd.h>

/* How long the compiler has to end before the alarm ends this helper. */
static const unsigned compiler_exit_limit_seconds = 30;

int main(int argc, char **argv) {
    (void)argv;
    if (argc <= 1)
        return 2;
    const pid_t compiler = getppid();
    if (compiler <= 1 || kill(compiler, SIGTERM) != 0)
        return 2;
    /* Stay until the compiler has ended: an answer before then could let it
       report a failed link instead of the interrupt. */
    alarm(compiler_exit_limit_seconds);
    while (getppid() == compiler)
        sched_yield();
    return 1;
}
