#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t data1;
    uint16_t data2;
    uint16_t data3;
    uint8_t data4[8];
} Guid;

typedef struct Counter Counter;

typedef struct {
    int32_t (*query_interface)(Counter *, const Guid *, uint64_t *);
    uint32_t (*add_ref)(Counter *);
    uint32_t (*release)(Counter *);
    uint32_t (*add)(Counter *, uint32_t);
    int32_t (*read)(Counter *, uint32_t *);
    Counter *(*another)(Counter *);
    uint32_t (*absorb)(Counter *, Counter *);
} CounterTable;

struct Counter {
    const CounterTable *table;
    uint32_t references;
    uint32_t total;
};

static const Guid counter_id = {
    0x94d99bdb, 0xf1f8, 0x4ab0, {0xb2, 0x36, 0x7d, 0xa0, 0x17, 0x0e, 0xda, 0xb1}};

static uint32_t live;

Counter *create_counter(void);

static int32_t query_interface(Counter *self, const Guid *id, uint64_t *object) {
    if (memcmp(id, &counter_id, sizeof counter_id) != 0) {
        *object = 0;
        return -1;
    }
    self->references += 1;
    *object = (uint64_t)(uintptr_t)self;
    return 0;
}

static uint32_t add_ref(Counter *self) {
    return ++self->references;
}

static uint32_t release(Counter *self) {
    uint32_t left = --self->references;
    if (left == 0) {
        live -= 1;
        free(self);
    }
    return left;
}

static uint32_t add(Counter *self, uint32_t amount) {
    return self->total += amount;
}

static int32_t read_total(Counter *self, uint32_t *total) {
    *total = self->total;
    return 0;
}

static Counter *another(Counter *self) {
    (void)self;
    return create_counter();
}

static uint32_t absorb(Counter *self, Counter *other) {
    return self->total += other->total;
}

static const CounterTable table = {
    query_interface, add_ref, release, add, read_total, another, absorb};

Counter *create_counter(void) {
    Counter *counter = malloc(sizeof *counter);
    if (counter != NULL) {
        counter->table = &table;
        counter->references = 1;
        counter->total = 0;
        live += 1;
    }
    return counter;
}

uint32_t total_of(Counter *counter) {
    return counter->total;
}

uint32_t live_counters(void) {
    return live;
}
