/*
 * The scalable vector runtime of @vesper/simd-host: AArch64 SVE and RISC-V
 * Vector 1.0 behind the C ABI `vesper_scalable_u8`, which the objects Vesper
 * emits for `VVec[Sve2, u8]` source call. Vesper has no scalable registers,
 * so the instructions are here, as GCC extended inline assembly.
 *
 * Vector values live in memory between operations: a vector is MAX_LANES
 * bytes, a predicate MASK_WORDS 64-bit words in the hardware's bit order.
 * Lanes and predicate bits at or above the thread's lane count are zero.
 *
 * On a CPU without the unit, Probe answers 0 and every other operation
 * aborts. Builds for any other architecture answer the same way.
 *
 * Every access under a predicate built from a lane count n <= MAX_LANES
 * reads or writes at most n bytes, whatever the thread's vector length, and
 * masked loads and stores never touch inactive lanes, so callers bound only
 * the active ones.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__) && (defined(__aarch64__) || defined(__riscv))
#include <sys/auxv.h>
#endif

#define MAX_LANES 256
#define WORD_BITS 64
#define MASK_WORDS (MAX_LANES / WORD_BITS)
#define MASK_BYTES (MASK_WORDS * sizeof(uint64_t))
#define SCAN_RESULT_BYTES (sizeof(uint64_t) + 1)
#define ALL_BYTES 0xff

/* Operations, in the ABI order the compiler emits (vectors.ves RT_*). */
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

enum compare { CMP_EQ, CMP_LTU };
enum binary { BIN_XOR, BIN_AND, BIN_OR, BIN_ADD };

/* Instruction sets `vesper_scalable_vector_bytes` answers for. */
enum isa { ISA_SVE = 1, ISA_RVV = 2 };

/* The RVV register group, as the vtype.vlmul field: 1 << group registers. */
enum lmul { LMUL_M1, LMUL_M2, LMUL_M4, LMUL_M8 };

typedef struct {
  uint8_t lanes[MAX_LANES];
} vector;

typedef struct {
  uint64_t words[MASK_WORDS];
} mask;

#if defined(_MSC_VER) && !defined(__clang__)
#define THREAD_LOCAL __declspec(thread)
#else
#define THREAD_LOCAL _Thread_local
#endif

static THREAD_LOCAL uint32_t register_group = LMUL_M1;

#if defined(__linux__) && defined(__aarch64__)

/* The kernel's AT_HWCAP and AT_HWCAP2 bits (asm/hwcap.h). */
#define HWCAP_SVE_BIT (1UL << 22)
#define HWCAP2_SVE2_BIT (1UL << 1)

#define SVE __attribute__((target("+sve")))

static int has_sve(void) { return (getauxval(AT_HWCAP) & HWCAP_SVE_BIT) != 0; }

SVE static size_t hardware_bytes(void) {
  size_t n;
  if (!has_sve()) {
    return 0;
  }
  __asm__ volatile("cntb %0" : "=r"(n));
  return n;
}

/* Lanes of the runtime's profile, which the emitted code requires to be SVE2. */
static size_t runtime_lanes(void) {
  size_t n;
  if ((getauxval(AT_HWCAP2) & HWCAP2_SVE2_BIT) == 0) {
    return 0;
  }
  n = hardware_bytes();
  return n <= MAX_LANES ? n : 0;
}

static size_t kernel_lanes(void) {
  size_t n = hardware_bytes();
  return n <= MAX_LANES ? n : 0;
}

SVE static void while_lt(size_t n, size_t lanes, mask *bits) {
  (void)lanes;
  memset(bits, 0, sizeof *bits);
  __asm__ volatile("whilelo p0.b, xzr, %[n]\n\t"
                   "str p0, [%[bits]]"
                   :
                   : [n] "r"(n), [bits] "r"(bits->words)
                   : "p0", "cc", "memory");
}

SVE static void splat(uint8_t value, size_t n, vector *out) {
  __asm__ volatile("whilelo p0.b, xzr, %[n]\n\t"
                   "dup z0.b, %w[v]\n\t"
                   "st1b z0.b, p0, [%[out]]"
                   :
                   : [n] "r"(n), [v] "r"((uint32_t)value), [out] "r"(out->lanes)
                   : "v0", "p0", "cc", "memory");
}

/* out[i] = bits[i] ? src[i] : passthru for i < n. */
SVE static void load_masked(const uint8_t *src, const mask *bits, uint8_t passthru, size_t n,
                            vector *out) {
  __asm__ volatile("ldr p0, [%[bits]]\n\t"
                   "whilelo p1.b, xzr, %[n]\n\t"
                   "and p0.b, p1/z, p0.b, p1.b\n\t"
                   "dup z1.b, %w[pt]\n\t"
                   "ld1b z0.b, p0/z, [%[src]]\n\t"
                   "sel z0.b, p0, z0.b, z1.b\n\t"
                   "st1b z0.b, p1, [%[out]]"
                   :
                   : [bits] "r"(bits->words), [n] "r"(n), [pt] "r"((uint32_t)passthru),
                     [src] "r"(src), [out] "r"(out->lanes)
                   : "v0", "v1", "p0", "p1", "cc", "memory");
}

/* dst[i] = lanes[i] for the active lanes i < n. */
SVE static void store_masked(uint8_t *dst, const mask *bits, size_t n, const vector *lanes) {
  __asm__ volatile("ldr p0, [%[bits]]\n\t"
                   "whilelo p1.b, xzr, %[n]\n\t"
                   "and p0.b, p1/z, p0.b, p1.b\n\t"
                   "ld1b z0.b, p1/z, [%[lanes]]\n\t"
                   "st1b z0.b, p0, [%[dst]]"
                   :
                   : [bits] "r"(bits->words), [n] "r"(n), [lanes] "r"(lanes->lanes), [dst] "r"(dst)
                   : "v0", "p0", "p1", "cc", "memory");
}

#define SVE_COMPARE(insn)                                                                          \
  __asm__ volatile("whilelo p1.b, xzr, %[n]\n\t"                                                   \
                   "ld1b z0.b, p1/z, [%[a]]\n\t"                                                   \
                   "ld1b z1.b, p1/z, [%[b]]\n\t" insn "\n\t"                                       \
                   "str p0, [%[bits]]"                                                             \
                   :                                                                               \
                   : [n] "r"(n), [a] "r"(a->lanes), [b] "r"(b->lanes), [bits] "r"(bits->words)     \
                   : "v0", "v1", "p0", "p1", "cc", "memory")

SVE static void compare(enum compare op, size_t n, const vector *a, const vector *b, mask *bits) {
  memset(bits, 0, sizeof *bits);
  if (op == CMP_EQ) {
    SVE_COMPARE("cmpeq p0.b, p1/z, z0.b, z1.b");
  } else {
    /* a < b unsigned is b > a (`cmphi`, "higher"). */
    SVE_COMPARE("cmphi p0.b, p1/z, z1.b, z0.b");
  }
}

#define SVE_BINARY(insn)                                                                           \
  __asm__ volatile("whilelo p1.b, xzr, %[n]\n\t"                                                   \
                   "ld1b z0.b, p1/z, [%[a]]\n\t"                                                   \
                   "ld1b z1.b, p1/z, [%[b]]\n\t" insn "\n\t"                                       \
                   "st1b z0.b, p1, [%[out]]"                                                       \
                   :                                                                               \
                   : [n] "r"(n), [a] "r"(a->lanes), [b] "r"(b->lanes), [out] "r"(out->lanes)       \
                   : "v0", "v1", "p1", "cc", "memory")

SVE static void binary(enum binary op, size_t n, const vector *a, const vector *b, vector *out) {
  switch (op) {
  case BIN_XOR:
    SVE_BINARY("eor z0.d, z0.d, z1.d");
    break;
  case BIN_AND:
    SVE_BINARY("and z0.d, z0.d, z1.d");
    break;
  case BIN_OR:
    SVE_BINARY("orr z0.d, z0.d, z1.d");
    break;
  case BIN_ADD:
    SVE_BINARY("add z0.b, z0.b, z1.b");
    break;
  }
}

SVE static uint8_t reduce_xor(size_t n, const vector *a) {
  uint32_t r;
  __asm__ volatile("whilelo p1.b, xzr, %[n]\n\t"
                   "ld1b z0.b, p1/z, [%[a]]\n\t"
                   "eorv b1, p1, z0.b\n\t"
                   "umov %w[r], v1.b[0]"
                   : [r] "=r"(r)
                   : [n] "r"(n), [a] "r"(a->lanes)
                   : "v0", "v1", "p1", "cc", "memory");
  return (uint8_t)r;
}

/* The delimiter count and XOR of a buffer in one strip-mined loop. */
SVE static void scan(const uint8_t *ptr, size_t len, uint8_t delim, uint64_t *count, uint8_t *xor) {
  uint64_t cnt, off;
  uint32_t x;
  __asm__ volatile("mov %[cnt], xzr\n\t"
                   "mov %[off], xzr\n\t"
                   "dup z1.b, %w[d]\n\t"
                   "dup z2.b, #0\n\t"
                   "1:\n\t"
                   "whilelo p0.b, %[off], %[len]\n\t"
                   "b.none 2f\n\t"
                   "ld1b z0.b, p0/z, [%[ptr], %[off]]\n\t"
                   "cmpeq p1.b, p0/z, z0.b, z1.b\n\t"
                   "incp %[cnt], p1.b\n\t"
                   /* Inactive lanes were zeroed by the load: XOR them freely. */
                   "eor z2.d, z2.d, z0.d\n\t"
                   "incb %[off]\n\t"
                   "b 1b\n\t"
                   "2:\n\t"
                   "ptrue p0.b\n\t"
                   "eorv b3, p0, z2.b\n\t"
                   "umov %w[x], v3.b[0]"
                   : [cnt] "=&r"(cnt), [off] "=&r"(off), [x] "=r"(x)
                   : [ptr] "r"(ptr), [len] "r"(len), [d] "r"((uint32_t)delim)
                   : "v0", "v1", "v2", "v3", "p0", "p1", "cc", "memory");
  *count = cnt;
  *xor = (uint8_t)x;
}

#define SCALABLE_ISA ISA_SVE

#elif defined(__linux__) && defined(__riscv) && __riscv_xlen == 64

#define HWCAP_V_BIT (1UL << ('V' - 'A'))

static size_t hardware_bytes(void) {
  size_t n;
  if ((getauxval(AT_HWCAP) & HWCAP_V_BIT) == 0) {
    return 0;
  }
  __asm__ volatile(".option push\n\t.option arch, +v\n\tcsrr %0, vlenb\n\t.option pop" : "=r"(n));
  return n;
}

/* Lanes of the whole register group, 0 if it outgrows the lane storage. */
static size_t runtime_lanes(void) {
  size_t n = hardware_bytes() << register_group;
  return n <= MAX_LANES ? n : 0;
}

static size_t kernel_lanes(void) { return runtime_lanes(); }

/*
 * v0 is the predicate. v8 and v16 head disjoint groups even at m8, and
 * reductions use a single register. For e8, tail-undisturbed and
 * mask-undisturbed, every vtype field but vlmul is zero, which keeps both a
 * masked load's passthrough and the scanner's short final strip intact.
 * Every block sets vl and vtype itself.
 */
#define RVV_CLOBBERS                                                                               \
  "memory", "v0", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18",       \
      "v19", "v20", "v21", "v22", "v23"

#define RVV_GROUP(count, body, ...)                                                                   \
  __asm__ volatile(".option push\n\t.option arch, +v\n\t"                                          \
                   "vsetvl zero, %[vl], %[vtype]\n\t" body ".option pop"                           \
                   :                                                                               \
                   : [vl] "r"(count), [vtype] "r"((size_t)register_group), __VA_ARGS__                \
                   : RVV_CLOBBERS)

static void while_lt(size_t n, size_t lanes, mask *bits) {
  memset(bits, 0, sizeof *bits);
  if (n == 0) {
    return;
  }
  /* Comparing with the last active index keeps a full 256-lane strip
   * representable at e8. */
  RVV_GROUP(lanes, "vid.v v8\n\tvmsleu.vx v0, v8, %[last]\n\tvsm.v v0, (%[bits])\n\t",
            [last] "r"(n - 1), [bits] "r"(bits->words));
}

static void splat(uint8_t value, size_t n, vector *out) {
  RVV_GROUP(n, "vmv.v.x v8, %[v]\n\tvse8.v v8, (%[out])\n\t", [v] "r"((size_t)value),
            [out] "r"(out->lanes));
}

static void load_masked(const uint8_t *src, const mask *bits, uint8_t passthru, size_t n,
                        vector *out) {
  RVV_GROUP(n,
            "vlm.v v0, (%[bits])\n\tvmv.v.x v8, %[pt]\n\tvle8.v v8, (%[src]), v0.t\n\t"
            "vse8.v v8, (%[out])\n\t",
            [bits] "r"(bits->words), [pt] "r"((size_t)passthru), [src] "r"(src),
            [out] "r"(out->lanes));
}

static void store_masked(uint8_t *dst, const mask *bits, size_t n, const vector *lanes) {
  RVV_GROUP(n, "vlm.v v0, (%[bits])\n\tvle8.v v8, (%[data])\n\tvse8.v v8, (%[dst]), v0.t\n\t",
            [bits] "r"(bits->words), [data] "r"(lanes->lanes), [dst] "r"(dst));
}

#define RVV_COMPARE(insn)                                                                          \
  RVV_GROUP(n, "vle8.v v8, (%[a])\n\tvle8.v v16, (%[b])\n\t" insn "\n\tvsm.v v0, (%[bits])\n\t",  \
            [a] "r"(a->lanes), [b] "r"(b->lanes), [bits] "r"(bits->words))

static void compare(enum compare op, size_t n, const vector *a, const vector *b, mask *bits) {
  memset(bits, 0, sizeof *bits);
  if (op == CMP_EQ) {
    RVV_COMPARE("vmseq.vv v0, v8, v16");
  } else {
    RVV_COMPARE("vmsltu.vv v0, v8, v16");
  }
}

#define RVV_BINARY(insn)                                                                           \
  RVV_GROUP(n, "vle8.v v8, (%[a])\n\tvle8.v v16, (%[b])\n\t" insn "\n\tvse8.v v8, (%[out])\n\t",  \
            [a] "r"(a->lanes), [b] "r"(b->lanes), [out] "r"(out->lanes))

static void binary(enum binary op, size_t n, const vector *a, const vector *b, vector *out) {
  switch (op) {
  case BIN_XOR:
    RVV_BINARY("vxor.vv v8, v8, v16");
    break;
  case BIN_AND:
    RVV_BINARY("vand.vv v8, v8, v16");
    break;
  case BIN_OR:
    RVV_BINARY("vor.vv v8, v8, v16");
    break;
  case BIN_ADD:
    RVV_BINARY("vadd.vv v8, v8, v16");
    break;
  }
}

static uint8_t reduce_xor(size_t n, const vector *a) {
  size_t r;
  __asm__ volatile(".option push\n\t.option arch, +v\n\t"
                   "vsetvl zero, %[vl], %[vtype]\n\t"
                   "vle8.v v8, (%[a])\n\t"
                   "vmv.s.x v16, zero\n\t"
                   "vredxor.vs v16, v8, v16\n\t"
                   "vmv.x.s %[r], v16\n\t"
                   ".option pop"
                   : [r] "=r"(r)
                   : [vl] "r"(n), [vtype] "r"((size_t)register_group), [a] "r"(a->lanes)
                   : RVV_CLOBBERS);
  return (uint8_t)r;
}

/*
 * The delimiter count and XOR of a buffer in one strip-mined loop. Each strip
 * takes vl = vsetvl(remaining), which may be below VLMAX near the end, and
 * the loop advances by whatever vl the hardware chose.
 */
static void scan(const uint8_t *ptr, size_t len, uint8_t delim, uint64_t *count, uint8_t *xor) {
  size_t t, c, x;
  uint64_t cnt;
  __asm__ volatile(".option push\n\t.option arch, +v\n\t"
                   "vsetvl %[t], zero, %[vtype]\n\t"
                   "vmv.v.i v16, 0\n\t"
                   "li %[cnt], 0\n\t"
                   "1:\n\t"
                   "beqz %[rem], 2f\n\t"
                   "vsetvl %[t], %[rem], %[vtype]\n\t"
                   "vle8.v v8, (%[ptr])\n\t"
                   "vmseq.vx v0, v8, %[d]\n\t"
                   "vcpop.m %[c], v0\n\t"
                   "add %[cnt], %[cnt], %[c]\n\t"
                   "vxor.vv v16, v16, v8\n\t"
                   "add %[ptr], %[ptr], %[t]\n\t"
                   "sub %[rem], %[rem], %[t]\n\t"
                   "j 1b\n\t"
                   "2:\n\t"
                   "vsetvl %[t], zero, %[vtype]\n\t"
                   "vmv.s.x v24, zero\n\t"
                   "vredxor.vs v24, v16, v24\n\t"
                   "vmv.x.s %[x], v24\n\t"
                   ".option pop"
                   : [ptr] "+&r"(ptr), [rem] "+&r"(len), [t] "=&r"(t), [c] "=&r"(c),
                     [cnt] "=&r"(cnt), [x] "=r"(x)
                   : [vtype] "r"((size_t)register_group), [d] "r"((size_t)delim)
                   : RVV_CLOBBERS, "v24");
  *count = cnt;
  *xor = (uint8_t)x;
}

#define SCALABLE_ISA ISA_RVV

#else

static size_t hardware_bytes(void) { return 0; }
static size_t runtime_lanes(void) { return 0; }
static size_t kernel_lanes(void) { return 0; }

/* Never reached: there are no lanes. */
static void while_lt(size_t n, size_t lanes, mask *bits) { abort(); }
static void splat(uint8_t value, size_t n, vector *out) { abort(); }
static void load_masked(const uint8_t *src, const mask *bits, uint8_t passthru, size_t n,
                        vector *out) {
  abort();
}
static void store_masked(uint8_t *dst, const mask *bits, size_t n, const vector *lanes) { abort(); }
static void compare(enum compare op, size_t n, const vector *a, const vector *b, mask *bits) {
  abort();
}
static void binary(enum binary op, size_t n, const vector *a, const vector *b, vector *out) {
  abort();
}
static uint8_t reduce_xor(size_t n, const vector *a) { abort(); }
static void scan(const uint8_t *ptr, size_t len, uint8_t delim, uint64_t *count, uint8_t *xor) {
  abort();
}

#define SCALABLE_ISA 0

#endif

static size_t count_ones(const mask *m) {
  size_t n = 0;
  for (size_t i = 0; i < MASK_WORDS; i++) {
    for (uint64_t w = m->words[i]; w != 0; w &= w - 1) {
      n++;
    }
  }
  return n;
}

/* Lanes 0..min(lanes, total - offset). */
static void active_mask(size_t offset, size_t total, size_t lanes, mask *out) {
  size_t left = total > offset ? total - offset : 0;
  while_lt(left < lanes ? left : lanes, lanes, out);
}

static void mask_logic(enum op op, size_t lanes, const mask *a, const mask *b, mask *out) {
  mask all;
  active_mask(0, lanes, lanes, &all);
  for (size_t i = 0; i < MASK_WORDS; i++) {
    uint64_t x = a->words[i];
    uint64_t y = b->words[i];
    uint64_t r = op == OP_MASK_AND ? x & y : op == OP_MASK_OR ? x | y : op == OP_MASK_XOR ? x ^ y : ~x;
    out->words[i] = r & all.words[i];
  }
}

static uint8_t fold(enum op op, size_t n, const vector *a) {
  uint8_t acc = a->lanes[0];
  for (size_t i = 1; i < n; i++) {
    uint8_t x = a->lanes[i];
    switch (op) {
    case OP_REDUCE_ADD:
      acc = (uint8_t)(acc + x);
      break;
    case OP_REDUCE_AND:
      acc &= x;
      break;
    case OP_REDUCE_OR:
      acc |= x;
      break;
    case OP_REDUCE_MIN:
      acc = x < acc ? x : acc;
      break;
    default:
      acc = x > acc ? x : acc;
      break;
    }
  }
  return acc;
}

/* Operand slots are copied before the result is written. */
static vector read_vector(uintptr_t at) {
  vector v;
  memcpy(v.lanes, (const void *)at, sizeof v.lanes);
  return v;
}

static mask read_mask(uintptr_t at) {
  mask m;
  memcpy(m.words, (const void *)at, sizeof m.words);
  return m;
}

static uintptr_t write_vector(uintptr_t out, const vector *v) {
  memcpy((void *)out, v->lanes, sizeof v->lanes);
  return out;
}

static uintptr_t write_mask(uintptr_t out, const mask *m) {
  memcpy((void *)out, m->words, sizeof m->words);
  return out;
}

/*
 * The ABI shared with the compiler: the word operands of a checked source
 * instruction. Vector and predicate operands point to initialized slots, and
 * an aggregate result has a writable slot at `out`, which is also the answer.
 * Load takes a byte address, the length available there, a predicate slot and
 * the passthrough byte; store takes the source vector slot in place of the
 * byte. No address is needed for a length of zero.
 */
uintptr_t vesper_scalable_u8(uintptr_t op, uintptr_t out, uintptr_t a, uintptr_t b, uintptr_t c,
                             uintptr_t d) {
  size_t lanes = runtime_lanes();
  vector r = {{0}};
  mask m = {{0}};
  if (lanes == 0) {
    /* A false probe is a normal dispatch result. No operation ever runs with
     * an invented width. */
    if (op == OP_PROBE) {
      return 0;
    }
    abort();
  }
  switch ((enum op)op) {
  case OP_PROBE:
    return lanes;
  case OP_ACTIVE:
    active_mask(a, b, lanes, &m);
    return write_mask(out, &m);
  case OP_SPLAT:
    splat((uint8_t)a, lanes, &r);
    return write_vector(out, &r);
  case OP_LOAD:
  case OP_STORE: {
    size_t n = b < lanes ? b : lanes;
    mask wanted = read_mask(c);
    mask prefix;
    mask active;
    active_mask(0, n, lanes, &prefix);
    mask_logic(OP_MASK_AND, lanes, &wanted, &prefix, &active);
    if (op == OP_LOAD) {
      if (count_ones(&active) == 0) {
        splat((uint8_t)d, lanes, &r);
      } else {
        load_masked((const uint8_t *)a, &active, (uint8_t)d, lanes, &r);
      }
      return write_vector(out, &r);
    }
    r = read_vector(d);
    if (count_ones(&active) != 0) {
      store_masked((uint8_t *)a, &active, lanes, &r);
    }
    return 0;
  }
  case OP_EQ:
  case OP_NE:
  case OP_LT:
  case OP_LE:
  case OP_GT:
  case OP_GE: {
    vector x = read_vector(a);
    vector y = read_vector(b);
    int swapped = op == OP_LE || op == OP_GT;
    enum compare cmp = op == OP_EQ || op == OP_NE ? CMP_EQ : CMP_LTU;
    compare(cmp, lanes, swapped ? &y : &x, swapped ? &x : &y, &m);
    if (op == OP_NE || op == OP_LE || op == OP_GE) {
      mask_logic(OP_MASK_NOT, lanes, &m, &m, &m);
    }
    return write_mask(out, &m);
  }
  case OP_MASK_AND:
  case OP_MASK_OR:
  case OP_MASK_XOR: {
    mask x = read_mask(a);
    mask y = read_mask(b);
    mask_logic((enum op)op, lanes, &x, &y, &m);
    return write_mask(out, &m);
  }
  case OP_MASK_NOT: {
    mask x = read_mask(a);
    mask_logic(OP_MASK_NOT, lanes, &x, &x, &m);
    return write_mask(out, &m);
  }
  case OP_COUNT:
  case OP_ANY:
  case OP_ALL: {
    mask x = read_mask(a);
    size_t set = count_ones(&x);
    return op == OP_COUNT ? set : op == OP_ANY ? set != 0 : set == lanes;
  }
  case OP_XOR:
  case OP_OR:
  case OP_AND:
  case OP_ADD: {
    vector x = read_vector(a);
    vector y = read_vector(b);
    enum binary bin = op == OP_XOR ? BIN_XOR : op == OP_OR ? BIN_OR : op == OP_AND ? BIN_AND : BIN_ADD;
    binary(bin, lanes, &x, &y, &r);
    return write_vector(out, &r);
  }
  case OP_NOT: {
    vector x = read_vector(a);
    vector ones = {{0}};
    splat(ALL_BYTES, lanes, &ones);
    binary(BIN_XOR, lanes, &x, &ones, &r);
    return write_vector(out, &r);
  }
  case OP_REDUCE_XOR: {
    vector x = read_vector(a);
    return reduce_xor(lanes, &x);
  }
  case OP_REDUCE_ADD:
  case OP_REDUCE_AND:
  case OP_REDUCE_OR:
  case OP_REDUCE_MIN:
  case OP_REDUCE_MAX: {
    vector x = read_vector(a);
    return fold((enum op)op, lanes, &x);
  }
  case OP_SELECT: {
    mask chosen = read_mask(a);
    vector yes = read_vector(b);
    r = read_vector(c);
    if (count_ones(&chosen) != 0) {
      store_masked(r.lanes, &chosen, lanes, &yes);
    }
    return write_vector(out, &r);
  }
  }
  abort();
}

/* The bytes of one vector register of `isa` on this thread, 0 without it. */
uint64_t vesper_scalable_vector_bytes(uint32_t isa) {
  return isa == SCALABLE_ISA ? hardware_bytes() : 0;
}

/* The runtime's lanes on this thread, 0 if it cannot run. */
uint64_t vesper_scalable_lanes(void) { return runtime_lanes(); }

/*
 * Choose this thread's RVV register group and answer the previous one. A
 * group wider than MAX_LANES leaves no lanes, so a kernel's probe fails. SVE
 * has one register per group and ignores it.
 */
uint32_t vesper_scalable_set_lmul(uint32_t group) {
  uint32_t previous = register_group;
  register_group = group <= LMUL_M8 ? group : LMUL_M1;
  return previous;
}

/*
 * The delimiter count and XOR of `data` in one block of instructions, without
 * the per-operation round trips through memory. `out` takes the count (eight
 * bytes, host order) and the XOR (one). Answers 0, writing nothing, without a
 * vector unit or with `out` too short.
 */
uint32_t vesper_scalable_scan(const uint8_t *data, size_t len, uint8_t delim, uint8_t *out,
                              size_t out_len) {
  uint64_t count = 0;
  uint8_t checksum = 0;
  if (kernel_lanes() == 0 || out_len < SCAN_RESULT_BYTES) {
    return 0;
  }
  scan(data, len, delim, &count, &checksum);
  memcpy(out, &count, sizeof count);
  out[sizeof count] = checksum;
  return 1;
}
