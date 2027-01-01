# Native worker resource screening

The native worker scheduling admission path calls `resource_uses`
from `worker_body_valid` in
`packages/vesper-stage2-native/src/worker_job.ves` (source blob
`97e9adb274a85800a34288c197cc8220af169979`). This is an extracted
proof of that resource-screening predicate, not a proof of the entire
worker lowering or scheduling transformation.

## Theorems and premises

The actual `has_value`, `references_owner`, and `resource_uses`
definitions are copied without modification. The projection retains
the production operand word and tag readers (including normalization
of SourceOffset to Raw), the instruction row, sequence plan, numeric
helpers, and enum values. It projects `L` to the operation tables
and replaces only the two fixed-instruction classification operations
with read-only values. For correspondence to the production predicate,
`atomic_class` and `sequence_class` must equal the real
`atomic_operation(low, inst)` and `sequence_op(low, inst)` results for
this instruction, and the projected word/tag arrays must equal the
production arrays. No theorem about the classifiers is assumed or claimed.

- `scan_pairs` and `has_value_exact` relate the emitted finite
  pair scan and complete entry to an explicit disjunction over pairs,
  at fuel `extra + 3 + 12*n` and `extra + 5 + 12*n`
  respectively. The scratch array has an even number of words,
  `i.toNat + 2*n = values.size` for the scan and
  `2*n = values.size` for the entry; its size is less than 2^64.
  Each row matches the ID and either the requested member or the
  NO_VALUE wildcard. `anyPairs_iff` characterizes the disjunction
  using an existential bounded row index.
- `screen_scan` proves the emitted operand loop equals the
  finite conjunctive model `allSafe`, given
  `i.toNat + n = bound.toNat`, the scratch-array premises, and
  fuel `extra + 5 + 12*pairs + 20*n`. `has_value_enough`
  and `screen_enough` give equivalent sufficient-fuel forms.
- `entry_exact` covers the complete emitted entry, including
  selecting TryGet, Load or FetchAdd, matching the associated
  tracked field, requiring the In pass and matching encoded root,
  then screening every operand. It uses
  `extra + 30 + 12*pairs + 20*n` fuel, `n = inst.n.toNat`
  and `inst.a.toNat + n < 2^64`, in addition to the even
  scratch-array premise.
- `owner_reference_exact` characterizes direct Name and
  OptName owner references through the emitted reader. `allSafe_iff`
  characterizes the model by universally quantified operand rows.
  `screen_accepted_iff` combines both the full entry and universal
  operand model: acceptance is equivalent to every operand satisfying
  `rowSafe`. A reference to this owner must be at the designated
  owner receiver slot and a tracked Value must be at the designated
  value receiver slot, in either case with the receiver allowed.

The model uses the actual emitted total word/tag accessors and modular
receiver-slot arithmetic. To apply the result to a well-formed
production call, the instruction operand segment and receiver slots
must also be valid indices into the real tables (and the receiver-slot
calculation must not wrap). The theorem is over the extracted finite
Option interpretation, not arbitrary partial evaluation, classifier
correctness, memory ownership of the full worker body, interleaving,
schedule equivalence, or backend machine code.

## Reproduction

Use the official bootstrap-vesper-4 Linux x86-64 executable built from
source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`:
[release archive](https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-4/vesper-bootstrap-4-x86_64-unknown-linux-gnu.tar.xz).
Archive SHA-256:
`ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`.
Executable SHA-256:
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

Save the following exact standalone projection as `worker_resource.ves`
in a temporary replay directory. Copy `WorkerResource.lean` to the same
directory. Set `VESPER` and `LEAN` to the pinned absolute executables.

```vesper
pub const NO_VALUE: u64 = 0xffffffffffffffff;

pub fn inc(value: u64) -> u64 {
    value +% 1
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn w(value: u32) -> u64 {
    widen_u64(value)
}

pub fn u64_at(in seq: ChunkSeq[u64], i: u64) -> u64 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub const ARGUMENT_WORDS: u64 = 4;

pub const ARGUMENT_VALUE: u64 = 1;

pub const ARGUMENT_ROOT: u64 = 2;

pub const CALL_ARGUMENTS: u64 = 2;

pub fn call_argument(at: u64, index: u64) -> u64 {
    add(add(at, CALL_ARGUMENTS), index *% ARGUMENT_WORDS)
}

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}

pub enum Tag: _ {
    Raw = 0,
    Name = 1,
    OptName = 2,
    Type = 3,
    Path = 4,
    Pool = 5,
    Value = 6,
    Block = 7,
    // Internal lowering provenance only. Read and serialized as Raw.
    SourceOffset = 8,
}

pub enum AtomicBuiltin: _ {
    None = 0,
    New = 1,
    Load = 2,
    FetchAdd = 3,
}

pub enum SequenceOp: _ {
    New = 0,
    WithCapacity = 1,
    Push = 2,
    Length = 3,
    Get = 4,
    Finish = 5,
    View = 6,
    ViewLength = 7,
    ViewGet = 8,
    Set = 9,
    Clear = 10,
    Truncate = 11,
    Pop = 12,
    TryGet = 13,
    TrySet = 14,
    SubSlice = 15,
    Extend = 16,
    VectorLoad = 17,
    VectorStore = 18,
}

pub copy struct InstRow {
    dest: u32,
    ty: u32,
    s0: u64,
    s1: u64,
    has_token: u64,
    tin: u64,
    tout: u64,
    fallible: u64,
    op: u8,
    // operands: ops[a..a+n]
    a: u64,
    n: u64,
}

pub copy struct WorkerSequencePlan {
    constructor: u32,
    append: u32,
    moved: u32,
    capacity: u64,
    job_type: u32,
    job_value: u32,
    job_owner: u32,
    sequence_field: u64,
    atomic_field: u64,
    atomic_constructor: u32,
    atomic_read: u32,
    atomic_load: u32,
    schedule: u32,
    schedule_name: u32,
    worker_name: u32,
    release_block: u64,
}

pub struct Program {
    ops: ChunkSeq[u64],
    tags: ChunkSeq[u8],
}

impl Program {
    pub fn op(in self, i: u64) -> u64 {
        u64_at(in self.ops, i)
    }

    pub fn tag(in self, i: u64) -> u8 {
        let mut kind: u8 = 0;
        if let Option::Some(x) = self.tags.try_get(i) {
            kind = x;
        }
        if kind == Tag::SourceOffset {
            Tag::Raw
        } else {
            kind
        }
    }
}

// Project only the production operation table and the two fixed-instruction classifier results.
pub struct L {
    program: Program,
    atomic_class: u8,
    sequence_class: Option[u8],
}

fn atomic_operation(in low: L, inst: InstRow) -> u8 {
    low.atomic_class
}

fn sequence_op(in low: L, inst: InstRow) -> Option[u8] {
    low.sequence_class
}

fn has_value(in values: Slice[u64], id: u64, member: u64) -> bool {
    let mut i = 0;
    while i < values.len() {
        if values.try_get(i) == Option::Some(id)
            && (member == NO_VALUE || values.try_get(inc(i)) == Option::Some(member))
        {
            return true;
        }
        i = inc(inc(i));
    }
    false
}

fn references_owner(in low: L, at: u64, root: u32) -> bool {
    let tag = low.program.tag(at);
    let word = low.program.op(at);
    (tag == Tag::Name && word == w(root)) || (tag == Tag::OptName && word == inc(w(root)))
}

fn resource_uses(
    in low: L,
    inst: InstRow,
    root: u32,
    in values: ChunkSeq[u64],
    plan: WorkerSequencePlan,
) -> bool {
    let receiver = call_argument(inst.a, 0);
    let value = add(receiver, ARGUMENT_VALUE);
    let owner = add(receiver, ARGUMENT_ROOT);
    let op = atomic_operation(in low, inst);
    let sequence_use = sequence_op(in low, inst) == Option::Some(SequenceOp::TryGet)
        && has_value(in values.as_slice(), low.program.op(value), plan.sequence_field);
    let atomic_use = (op == AtomicBuiltin::Load || op == AtomicBuiltin::FetchAdd)
        && has_value(in values.as_slice(), low.program.op(value), plan.atomic_field);
    let receiver_ok = (sequence_use || atomic_use)
        && low.program.op(receiver) == TyPass::In
        && low.program.op(owner) == inc(w(root));
    for at in inst.a..add(inst.a, inst.n) {
        if references_owner(in low, at, root) && !(receiver_ok && at == owner) {
            return false;
        }
        if low.program.tag(at) == Tag::Value {
            let value_id = low.program.op(at);
            if has_value(in values.as_slice(), value_id, NO_VALUE)
                && !(receiver_ok && at == value)
            {
                return false;
            }
        }
    }
    true
}

```

```sh
"$VESPER" check worker_resource.ves
"$VESPER" emit worker_resource.ves --emit lean -o WorkerResourceExtract.lean
"$VESPER" emit worker_resource.ves --emit lean --no-opt -o WorkerResourceNoOpt.lean
cmp WorkerResourceExtract.lean WorkerResourceNoOpt.lean
"$LEAN" -o WorkerResourceExtract.olean WorkerResourceExtract.lean
LEAN_PATH=. "$LEAN" WorkerResource.lean
```

Observed with the above pinned tools: source check passed, both emissions
were byte-identical, the generated unit compiled, and the combined
proof file kernel-checked all ten source/model theorems listed in
`#print axioms` and twelve concrete controls, with only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`. The
elementary `inc_exact` rewrite is also checked in the proof.
SHA-256 of the input:
`1d9be7f95c6541324da1aad28bffe73273953afed10a68ce3cec640de603dbf1`;
of both generated Lean inputs:
`810335ccc901b48230fbf6fee3750a4c54a12ee4171e81d21e051fbc9c3a2186`;
of the combined proof:
`06cd3a12178e3135d9abd1d36977145514e39ad45a06695fb8cb6c3251d13bd8`.

The controls include second-row membership, wrong field, wildcard,
successful sequence read and both atomic operations, misplaced owner,
misplaced value, wrong pass, wrong root, wrong classifier, and wrong
resource member.

## Mutation sensitivity

Four independent substitutions in the Vesper projection were checked,
emitted and compiled against the same toolchain. For each, retain the
`WorkerResourceControls` definitions and only the named original
concrete theorem from the proof file. Replay that theorem against
the mutated emitted unit, then replace just its expected Boolean
result with the changed one and replay again.

| Single source mutation | Unchanged theorem disproved | Changed result kernel-checked |
|---|---|---|
| `i = inc(inc(i));` → `i = inc(inc(inc(inc(i))));` | `pair_second` | false |
| `receiver_ok && at == owner` → `receiver_ok && at == at` | `extra_owner` | true |
| `&& low.program.op(receiver) == TyPass::In` → `&& true` | `wrong_mode` | true |
| `&& low.program.op(owner) == inc(w(root));` → `&& true;` | `wrong_root` | true |

All four original concrete theorems were rejected by `decide` as false,
and all four changed witnesses passed with the same three standard
axioms. A replay of the entire symbolic proof on the stride mutant
was interrupted during elaboration; the evidence here is specifically
the completed concrete kernel mutation controls, not full symbolic
mutation rejection.
