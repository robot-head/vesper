/*
 * Checks @vesper/simd-host's scalable runtime (c/scalable.c) against scalar
 * references at whatever vector length this CPU has: every operation of the
 * `vesper_scalable_u8` ABI, the one-block scanner, guard pages, and, built
 * with -DSOURCE_KERNEL=mark_sve or mark_rvv, the object Vesper emits from
 * simd-scalable.ves. Run under QEMU at several vector lengths by
 * `aspect ci test-scalable-vectors`.
 *
 * usage: simd-scalable present|absent
 *
 * `present` requires the CPU's vector unit (SVE or RVV); `absent` requires
 * that every entry point reports it missing.
 */
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

uintptr_t vesper_scalable_u8(uintptr_t op, uintptr_t out, uintptr_t a, uintptr_t b, uintptr_t c,
                             uintptr_t d);
uint64_t vesper_scalable_vector_bytes(uint32_t isa);
uint64_t vesper_scalable_lanes(void);
uint32_t vesper_scalable_set_lmul(uint32_t group);
uint32_t vesper_scalable_scan(const uint8_t *data, size_t len, uint8_t delim, uint8_t *out,
                              size_t out_len);

enum op {
  OP_PROBE,
  OP_ACTIVE,
  OP_SPLAT,
  OP_LOAD,
  OP_STORE,
  OP_EQ,
  OP_NE,
  OP_LT,
  OP_LE,
  OP_GT,
  OP_GE,
  OP_MASK_AND,
  OP_MASK_OR,
  OP_MASK_XOR,
  OP_MASK_NOT,
  OP_COUNT,
  OP_ANY,
  OP_ALL,
  OP_XOR,
  OP_OR,
  OP_AND,
  OP_ADD,
  OP_NOT,
  OP_REDUCE_XOR,
  OP_REDUCE_ADD,
  OP_REDUCE_AND,
  OP_REDUCE_OR,
  OP_REDUCE_MIN,
  OP_REDUCE_MAX,
  OP_SELECT,
};

enum {
  MAX_LANES = 256,
  WORD_BITS = 64,
  MASK_WORDS = MAX_LANES / WORD_BITS,
  ISA_SVE = 1,
  ISA_RVV = 2,
  LMUL_GROUPS = 4,
  SCAN_RESULT_BYTES = sizeof(uint64_t) + 1,
  ROUNDS = 64,
  SCAN_OFFSETS = 32,
  SCAN_LENGTHS = 300,
  MEDIUM_SCAN = 1000,
  LONG_SCAN = 4096,
  SCAN_BYTES = LONG_SCAN + 2 * SCAN_OFFSETS,
  NEWLINE_EVERY = 7,
  MEMORY_BYTES = 3 * MAX_LANES + 2,
  GUARDED_LANES = 64,
  PASSTHRU = 0xee,
  SOURCE_NEEDLE = 0,
  SOURCE_REPLACEMENT = 231,
  SOURCE_LONG = 65539,
  CHECKSUM_RADIX = 256,
};

typedef struct {
  uint8_t lanes[MAX_LANES];
} vector;

typedef struct {
  uint64_t words[MASK_WORDS];
} mask;

#define SLOT(x) ((uintptr_t)(x))

#define CHECK(condition)                                                                           \
  do {                                                                                             \
    if (!(condition)) {                                                                            \
      fprintf(stderr, "%s:%d: lanes %zu: %s\n", __FILE__, __LINE__, context_lanes, #condition);    \
      exit(1);                                                                                     \
    }                                                                                              \
  } while (0)

static size_t context_lanes;

static uint64_t rng_state = 0x9e3779b97f4a7c15u;

static uint64_t rnd(void) {
  rng_state ^= rng_state >> 12;
  rng_state ^= rng_state << 25;
  rng_state ^= rng_state >> 27;
  return rng_state * 0x2545f4914f6cdd1du;
}

static void fill(uint8_t *out, size_t n) {
  for (size_t i = 0; i < n; i++) {
    out[i] = (uint8_t)rnd();
  }
}

static int bit(const mask *m, size_t lane) {
  return (m->words[lane / WORD_BITS] >> (lane % WORD_BITS)) & 1;
}

static void set_bit(mask *m, size_t lane) {
  m->words[lane / WORD_BITS] |= (uint64_t)1 << (lane % WORD_BITS);
}

/* About three lanes in four, below `n`. */
static mask random_mask(size_t n) {
  mask m = {{0}};
  for (size_t i = 0; i < n; i++) {
    if ((rnd() & 3) != 0) {
      set_bit(&m, i);
    }
  }
  return m;
}

static uintptr_t op2(enum op op, void *out, const void *a, const void *b) {
  return vesper_scalable_u8(op, SLOT(out), SLOT(a), SLOT(b), 0, 0);
}

static uintptr_t op1(enum op op, void *out, const void *a) { return op2(op, out, a, NULL); }

static mask active(size_t offset, size_t total) {
  mask m;
  vesper_scalable_u8(OP_ACTIVE, SLOT(&m), offset, total, 0, 0);
  return m;
}

static vector splat(uint8_t value) {
  vector v;
  vesper_scalable_u8(OP_SPLAT, SLOT(&v), value, 0, 0, 0);
  return v;
}

static vector load(const uint8_t *at, size_t available, const mask *m, uint8_t passthru) {
  vector v;
  vesper_scalable_u8(OP_LOAD, SLOT(&v), SLOT(at), available, SLOT(m), passthru);
  return v;
}

static void store(uint8_t *at, size_t available, const mask *m, const vector *v) {
  vesper_scalable_u8(OP_STORE, 0, SLOT(at), available, SLOT(m), SLOT(v));
}

/* The first `n` lanes of `bytes`, zero above. */
static vector vector_of(const uint8_t *bytes, size_t n) {
  vector v = {{0}};
  memcpy(v.lanes, bytes, n);
  return v;
}

static void predicates(size_t n) {
  const size_t totals[] = {0, 1, n - 1, n, n + 1, 3 * n + 5};
  for (size_t t = 0; t < sizeof totals / sizeof *totals; t++) {
    size_t total = totals[t];
    const size_t offsets[] = {0, 1, n / 2, n, total, total + 1};
    for (size_t o = 0; o < sizeof offsets / sizeof *offsets; o++) {
      size_t offset = offsets[o];
      size_t left = total > offset ? total - offset : 0;
      size_t want = left < n ? left : n;
      mask m = active(offset, total);
      CHECK(op1(OP_COUNT, NULL, &m) == want);
      for (size_t lane = 0; lane < MAX_LANES; lane++) {
        CHECK(bit(&m, lane) == (lane < want));
      }
    }
  }
  mask all = active(0, n);
  mask none = {{0}};
  mask inverse;
  CHECK(op1(OP_COUNT, NULL, &all) == n);
  CHECK(op1(OP_ALL, NULL, &all) == 1 && op1(OP_ANY, NULL, &all) == 1);
  op1(OP_MASK_NOT, &inverse, &all);
  CHECK(op1(OP_COUNT, NULL, &inverse) == 0 && op1(OP_ANY, NULL, &inverse) == 0);
  CHECK(op1(OP_ALL, NULL, &inverse) == 0);
  op1(OP_MASK_NOT, &inverse, &none);
  CHECK(memcmp(&inverse, &all, sizeof all) == 0);
}

static void splats(size_t n) {
  const uint8_t values[] = {0, 1, 0x5c, 0x80, 0xff};
  for (size_t k = 0; k < sizeof values; k++) {
    vector v = splat(values[k]);
    for (size_t i = 0; i < MAX_LANES; i++) {
      CHECK(v.lanes[i] == (i < n ? values[k] : 0));
    }
  }
}

/* Loads and stores against a model, including strips that run past the end
 * of the buffer: only lanes below the available length are touched. */
static void memory(size_t n) {
  static uint8_t data[MEMORY_BYTES], out[MEMORY_BYTES], before[MEMORY_BYTES];
  for (size_t round = 0; round < ROUNDS; round++) {
    size_t len = rnd() % (3 * n + 2);
    size_t offset = len == 0 ? 0 : rnd() % len;
    size_t available = len - offset;
    fill(data, len);
    mask m = random_mask(n);
    uint8_t passthru = (uint8_t)rnd();
    vector v = load(len == 0 ? NULL : data + offset, available, &m, passthru);
    for (size_t i = 0; i < MAX_LANES; i++) {
      uint8_t want = i >= n ? 0 : bit(&m, i) && i < available ? data[offset + i] : passthru;
      CHECK(v.lanes[i] == want);
    }
    fill(out, sizeof out);
    memcpy(before, out, sizeof out);
    vector src = v;
    for (size_t i = 0; i < n; i++) {
      src.lanes[i] ^= 0xa5;
    }
    store(len == 0 ? NULL : out + offset, available, &m, &src);
    for (size_t j = 0; j < sizeof out; j++) {
      size_t lane = j - offset;
      int selected = j >= offset && lane < n && lane < available && bit(&m, lane);
      CHECK(out[j] == (selected ? src.lanes[lane] : before[j]));
    }
  }
}

static uint8_t folded(enum op op, const uint8_t *x, size_t n) {
  uint8_t acc = x[0];
  for (size_t i = 1; i < n; i++) {
    acc = op == OP_REDUCE_XOR   ? acc ^ x[i]
          : op == OP_REDUCE_ADD ? (uint8_t)(acc + x[i])
          : op == OP_REDUCE_AND ? acc & x[i]
          : op == OP_REDUCE_OR  ? acc | x[i]
          : op == OP_REDUCE_MIN ? (x[i] < acc ? x[i] : acc)
                                : (x[i] > acc ? x[i] : acc);
  }
  return acc;
}

static void lane_operations(size_t n) {
  for (size_t round = 0; round < ROUNDS; round++) {
    uint8_t a[MAX_LANES], b[MAX_LANES];
    fill(a, n);
    fill(b, n);
    for (size_t i = 0; i < n; i++) {
      if ((rnd() & 3) == 0) {
        b[i] = a[i];
      }
    }
    vector va = vector_of(a, n), vb = vector_of(b, n), r;
    for (enum op op = OP_EQ; op <= OP_GE; op++) {
      mask m;
      op2(op, &m, &va, &vb);
      for (size_t i = 0; i < MAX_LANES; i++) {
        int want = i < n && (op == OP_EQ   ? a[i] == b[i]
                             : op == OP_NE ? a[i] != b[i]
                             : op == OP_LT ? a[i] < b[i]
                             : op == OP_LE ? a[i] <= b[i]
                             : op == OP_GT ? a[i] > b[i]
                                           : a[i] >= b[i]);
        CHECK(bit(&m, i) == want);
      }
    }
    for (enum op op = OP_XOR; op <= OP_NOT; op++) {
      if (op == OP_NOT) {
        op1(op, &r, &va);
      } else {
        op2(op, &r, &va, &vb);
      }
      for (size_t i = 0; i < MAX_LANES; i++) {
        uint8_t want = i >= n        ? 0
                       : op == OP_XOR ? a[i] ^ b[i]
                       : op == OP_OR  ? a[i] | b[i]
                       : op == OP_AND ? a[i] & b[i]
                       : op == OP_ADD ? (uint8_t)(a[i] + b[i])
                                      : (uint8_t)~a[i];
        CHECK(r.lanes[i] == want);
      }
    }
    for (enum op op = OP_REDUCE_XOR; op <= OP_REDUCE_MAX; op++) {
      CHECK(op1(op, NULL, &va) == folded(op, a, n));
    }
    mask x = random_mask(n), y = random_mask(n), z;
    for (enum op op = OP_MASK_AND; op <= OP_MASK_NOT; op++) {
      op2(op, &z, &x, &y);
      size_t set = 0;
      for (size_t i = 0; i < MAX_LANES; i++) {
        int p = bit(&x, i), q = bit(&y, i);
        int want = i < n && (op == OP_MASK_AND   ? p && q
                             : op == OP_MASK_OR  ? p || q
                             : op == OP_MASK_XOR ? p != q
                                                 : !p);
        CHECK(bit(&z, i) == want);
        set += (size_t)want;
      }
      CHECK(op1(OP_COUNT, NULL, &z) == set);
      CHECK(op1(OP_ANY, NULL, &z) == (set != 0));
      CHECK(op1(OP_ALL, NULL, &z) == (set == n));
    }
    vesper_scalable_u8(OP_SELECT, SLOT(&r), SLOT(&x), SLOT(&va), SLOT(&vb), 0);
    for (size_t i = 0; i < MAX_LANES; i++) {
      uint8_t want = i >= n ? 0 : bit(&x, i) ? a[i] : b[i];
      CHECK(r.lanes[i] == want);
    }
  }
}

typedef struct {
  uint64_t matches;
  uint8_t xor ;
} counts;

static counts reference(const uint8_t *data, size_t len, uint8_t delim) {
  counts c = {0, 0};
  for (size_t i = 0; i < len; i++) {
    c.matches += data[i] == delim;
    c.xor ^= data[i];
  }
  return c;
}

/* §14.3's scanner, one operation at a time. */
static counts strip_scan(const uint8_t *data, size_t len, uint8_t delim) {
  counts c = {0, 0};
  vector needle = splat(delim), acc = splat(0);
  for (size_t at = 0; at < len;) {
    mask m = active(at, len), hits;
    vector chunk = load(data + at, len - at, &m, 0);
    op2(OP_EQ, &hits, &chunk, &needle);
    op2(OP_MASK_AND, &hits, &hits, &m);
    c.matches += op1(OP_COUNT, NULL, &hits);
    op2(OP_XOR, &acc, &acc, &chunk);
    at += op1(OP_COUNT, NULL, &m);
  }
  c.xor = (uint8_t)op1(OP_REDUCE_XOR, NULL, &acc);
  return c;
}

static counts block_scan(const uint8_t *data, size_t len, uint8_t delim) {
  uint8_t out[SCAN_RESULT_BYTES];
  counts c;
  CHECK(vesper_scalable_scan(data, len, delim, out, sizeof out) == 1);
  memcpy(&c.matches, out, sizeof c.matches);
  c.xor = out[sizeof c.matches];
  return c;
}

static void check_scan(const uint8_t *data, size_t len, uint8_t delim) {
  counts want = reference(data, len, delim);
  counts per_op = strip_scan(data, len, delim);
  counts block = block_scan(data, len, delim);
  CHECK(per_op.matches == want.matches && per_op.xor == want.xor);
  CHECK(block.matches == want.matches && block.xor == want.xor);
}

static void scanners(void) {
  static uint8_t data[SCAN_BYTES];
  uint8_t small[SCAN_RESULT_BYTES - 1];
  const uint8_t delims[] = {0, 7, '\n', 255};
  fill(data, sizeof data);
  for (size_t i = 0; i < sizeof data; i += NEWLINE_EVERY) {
    data[i] = '\n';
  }
  CHECK(vesper_scalable_scan(data, 1, 0, small, sizeof small) == 0);
  for (size_t d = 0; d < sizeof delims; d++) {
    for (size_t offset = 0; offset < SCAN_OFFSETS; offset++) {
      for (size_t len = 0; len < SCAN_LENGTHS; len++) {
        check_scan(data + offset, len, delims[d]);
      }
      check_scan(data + offset, MEDIUM_SCAN, delims[d]);
      check_scan(data + offset, LONG_SCAN, delims[d]);
    }
  }
}

#ifdef SOURCE_KERNEL
uint64_t SOURCE_KERNEL(const uintptr_t *data, uint64_t n, uint8_t needle, uint8_t replacement);
#endif

/* The emitted source kernel on `len` bytes: its slice ABI, loop and mutable
 * stores with the predicated instructions, and its refusal without them. */
static void source_strip(uint8_t *bytes, size_t len) {
#ifdef SOURCE_KERNEL
  static uint8_t expected[SOURCE_LONG];
  uint64_t want = UINT64_MAX;
  CHECK(len <= sizeof expected);
  memcpy(expected, bytes, len);
  if (vesper_scalable_lanes() != 0) {
    uint64_t count = 0;
    uint8_t checksum = 0;
    for (size_t i = 0; i < len; i++) {
      checksum ^= expected[i];
      if (expected[i] == SOURCE_NEEDLE) {
        expected[i] = SOURCE_REPLACEMENT;
        count++;
      }
    }
    want = count * CHECKSUM_RADIX + checksum;
  }
  uintptr_t header[] = {len, 0, SLOT(bytes)};
  uintptr_t slice[] = {SLOT(header), 0, len};
  CHECK(SOURCE_KERNEL(slice, len, SOURCE_NEEDLE, SOURCE_REPLACEMENT) == want);
  CHECK(memcmp(bytes, expected, len) == 0);
#else
  (void)bytes;
  (void)len;
#endif
}

static void source_kernel(size_t n) {
  static uint8_t data[SOURCE_LONG];
  const size_t sizes[] = {0, 1, n == 0 ? 0 : n - 1, n, n + 1, 2 * n + 1, SOURCE_LONG};
  for (size_t k = 0; k < sizeof sizes / sizeof *sizes; k++) {
    for (size_t i = 0; i < sizes[k]; i++) {
      data[i] = (uint8_t)(i % NEWLINE_EVERY);
    }
    source_strip(data, sizes[k]);
  }
}

/* A strip whose tail lies on a PROT_NONE page loads and stores without
 * faulting: inactive lanes are never touched. */
static void guard_page(size_t n) {
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *base = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  CHECK(base != MAP_FAILED);
  CHECK(mprotect(base + page, page, PROT_NONE) == 0);
  for (size_t i = 0; i < page; i++) {
    base[i] = (uint8_t)i;
  }
  for (size_t k = 1; k <= n && k <= GUARDED_LANES; k++) {
    size_t offset = page - k;
    mask m = active(offset, page);
    /* The length claims a whole strip, so only the mask keeps the access on
     * the first page. */
    vector v = load(base + offset, n, &m, PASSTHRU);
    for (size_t i = 0; i < n; i++) {
      CHECK(v.lanes[i] == (i < k ? (uint8_t)(offset + i) : PASSTHRU));
    }
    vector flipped, ones = splat(0xff);
    op2(OP_XOR, &flipped, &v, &ones);
    store(base + offset, n, &m, &flipped);
    store(base + offset, n, &m, &v);
    source_strip(base + offset, k);
    store(base + offset, n, &m, &v);
    check_scan(base + offset, k, (uint8_t)(offset + 1));
  }
  CHECK(munmap(base, 2 * page) == 0);
}

static void unavailable(void) {
  uint8_t data[] = {1, 2, 3}, out[SCAN_RESULT_BYTES] = {0};
  CHECK(vesper_scalable_lanes() == 0);
  CHECK(vesper_scalable_u8(OP_PROBE, 0, 0, 0, 0, 0) == 0);
  CHECK(vesper_scalable_scan(data, sizeof data, 1, out, sizeof out) == 0);
  source_kernel(0);
}

int main(int argc, char **argv) {
  CHECK(argc == 2 && (strcmp(argv[1], "present") == 0 || strcmp(argv[1], "absent") == 0));
  uint64_t sve = vesper_scalable_vector_bytes(ISA_SVE);
  uint64_t rvv = vesper_scalable_vector_bytes(ISA_RVV);
  if (strcmp(argv[1], "absent") == 0) {
    CHECK(sve == 0 && rvv == 0);
    unavailable();
    puts("no vector unit: every path refused");
    return 0;
  }
#if defined(__aarch64__)
  CHECK(sve >= 16 && sve % 16 == 0 && rvv == 0);
#else
  CHECK(rvv >= 16 && rvv % 16 == 0 && sve == 0);
#endif
  uint64_t bytes = sve + rvv;
  /* SVE has one register per group, so only RVV's lanes follow the group. */
  uint32_t groups = rvv == 0 ? 1 : LMUL_GROUPS;
  for (uint32_t group = 0; group < groups; group++) {
    vesper_scalable_set_lmul(group);
    size_t n = vesper_scalable_lanes();
    uint64_t wanted = bytes << group;
    context_lanes = n;
    CHECK(n == (wanted <= MAX_LANES ? wanted : 0));
    if (n == 0) {
      unavailable();
      continue;
    }
    CHECK(vesper_scalable_u8(OP_PROBE, 0, 0, 0, 0, 0) == n);
    predicates(n);
    splats(n);
    memory(n);
    lane_operations(n);
    scanners();
    source_kernel(n);
    guard_page(n);
    printf("group %u: %zu lanes agree with the scalar reference\n", group, n);
  }
  CHECK(vesper_scalable_set_lmul(0) == groups - 1);
  return 0;
}
