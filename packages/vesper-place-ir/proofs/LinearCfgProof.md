# Semantic linear CFG balance correspondence

Chapter 1 (#7802). The production Place IR ownership balance verifier checks supplied semantic bind/borrow/use/kill/observe tokens at block boundaries. This standalone exact-source finite replay links the actual `verify_semantic_linear_cfg` and `check_and_observe` implementation and packed-set helpers to independent graph state observations. It does not establish the lowering's semantic token derivation, a whole-language linearity theorem, consistency of arbitrary corrupted tables, or preservation by any optimizer transformation.

## Exact production source

- `packages/vesper-place-ir/src/balance.ves` (`de1157c16faa73ebd772f69c06853c76fcdff1b6`)
- `packages/vesper-check-data/src/util.ves` (`f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`)

The source fixture copies the complete selected production enums/record, `word_at`, `slot_word`, `slot_mask`, `has`, `flip`, `set_of`, both actual verifier entry bodies, and the relevant arithmetic/default reader helpers, without replacing any production behavior. Fixture-only constructors supply explicit raw CFG tables and semantic token rows. The complete observation contains the exact diagnostic kind/block/slot, the full last observation word array (including preservation when no observe executes), and the ordinary public wrapper diagnostic. Its independent expected model uses sets and an explicit first-discovery FIFO worklist rather than packed bit operations.

Interpretation as a valid CFG requires supplied correctly derived semantic tokens and complete nonwrapping block/edge/operation spans; slot IDs lie in the declared finite slot universe, and packed word counts/products and queue bounds fit. The actual verifier fixes each incoming live state on first discovery, clears the used set at each block, checks returning live equality before successor scanning and compares incoming **live** state on repeated edges. Borrow requires live without consuming; use requires live and not-used, marks used, and kill requires both live and used before clearing both. An observation replaces the prior observation with the current live words; the last completed observation is preserved on later failure. Duplicate entry/exit IDs describe one set element. This does not strengthen the actual implementation into cross-block used-state propagation, check all unreachable blocks, establish eventual consumption on nonreturning paths, or prove unbounded graph termination. Malformed raw missing/out-of-range rows and rounded storage boundary cases are observed, not asserted language-valid.

The 93 finite kernel equations cover direct complete state and diagnostic outputs for individual operations, multiword slots, loops, equal/inconsistent joins, FIFO first-fault ordering, branch/return precedence, unreachable blocks, raw table boundaries and generated bounded graphs. These are concrete kernel replays of the actual emitted verifier. The separate symbolic proof abbreviates the actual emitted operation-dispatch and continuation argument lists; its 15 theorems cover word/bit read-write equations and every bind/borrow/use/kill/observe dispatch branch, preserving exact diagnostics and observation state or passing the exact updated live/used arrays to the unchanged emitted continuation. The arbitrary dispatcher state is supplied; no full dataflow or CFG invariant theorem is claimed.

## Replay

Use official bootstrap-vesper-4 source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Save the complete fixture below as scratch `Main.ves`. Expected check JSON no diagnostics; evaluator, JIT and native return 42. A failed independent observation returns its case index plus 100.

For compact replay retain all definitions before the first `// case 0:`, the complete case_91 and case_92 functions and `fn main()->u64 {if !case_91(){return 191;} if !case_92(){return 192;} 42}` in scratch `Compact.ves`. Full and compact normal emitted noncase/nonentry definitions must be identical. With scratch on the Lean module search path:

```
vesper emit Compact.ves --emit lean -o Extract.lean
lean -o Extract.olean Extract.lean
lean LinearCfgDirectProof.lean
lean LinearCfgDispatchProof.lean
```

Every direct state equation must kernel-check; the named replay fuel is a finite fixture allowance. The axiom audit may list only standard Lean logical axioms, not `sorryAx`.

## Source mutation controls

Apply one exact substitution to its named production function, leave all independent expected observations unchanged and run the full native fixture. The rejecting case is indexed below; its compact mutation also admits normal Lean emission. The missing-successor default substitution is distinguished by two bounded raw table-boundary controls: an entry block forwards empty live state to block 1, which binds a slot (1 or 128), observes and has a missing successor. The original skips an absent successor; the mutation fabricates a back edge to entry and reports branch-join imbalance at block 0, retaining the observation. The first returning case is 91; an isolated case_92 entry independently rejects at 192. For that single mutation, emit its compact source as `MutantExtract.lean`, compile that module, and kernel-check `LinearCfgMissingSuccessorMutantProof.lean` to prove both full changed arrays and rejection of each original array. The other source mutations are native/normal-emission controls, not independent kernel proofs.

| Production function | Original | Substitute | Rejecting case |
| --- | --- | --- | --- |
| `slot_word` | `widen_u64(slot) / SLOTS_PER_WORD` | `widen_u64(slot) % SLOTS_PER_WORD` | 15 |
| `slot_mask` | `wrapping_shl_u64(1, wrapping_u32(widen_u64(slot) % SLOTS_PER_WORD))` | `wrapping_shl_u64(1, 0)` | 15 |
| `flip` | `old ^ slot_mask(slot)` | `old \| slot_mask(slot)` | 3 |
| `set_of` | `if !has(in set, slot)` | `if true` | 16 |
| `check_and_observe` | `if n == 0` | `if n == 1` | 2 |
| `check_and_observe` | `let words = add(slots, SLOTS_PER_WORD -% 1) / SLOTS_PER_WORD;` | `let words = slots / SLOTS_PER_WORD;` | 2 |
| `check_and_observe` | `let at_exit = set_of(words, in exit);` | `let at_exit = set_of(words, in entry);` | 3 |
| `check_and_observe` | `let entry_live = set_of(words, in entry);` | `let entry_live = set_of(words, in exit);` | 3 |
| `check_and_observe` | `let _ = incoming.try_set(k, word_at(in entry_live.as_slice(), k));` | `let _ = incoming.try_set(k, 0);` | 2 |
| `check_and_observe` | `let _ = used.try_set(k, 0);` | `let _ = k;` | 24 |
| `check_and_observe` | `let _ = live.try_set(k, u64_at(in incoming, add(bi *% words, k)));` | `let _ = live.try_set(k, u64_at(in incoming,k));` | 26 |
| `check_and_observe` | `observed.clear();` | `let _ = 0;` | 2 |
| `check_and_observe` | `observed.extend(in live.as_slice());` | `observed.extend(in used.as_slice());` | 2 |
| `check_and_observe` | `if has(in live, slot) {                         return LinearIrCheck::LinIrBindOverLive(bi, slot);` | `if !has(in live, slot) {                         return LinearIrCheck::LinIrBindOverLive(bi, slot);` | 4 |
| `check_and_observe` | `return LinearIrCheck::LinIrBindOverLive(bi, slot);` | `return LinearIrCheck::LinIrUseWithoutLive(bi, slot);` | 10 |
| `check_and_observe` | `SemLinearOp::SemBorrowLinear(slot) => {                     if !has(in live, slot)` | `SemLinearOp::SemBorrowLinear(slot) => {                     if has(in live, slot)` | 2 |
| `check_and_observe` | `SemLinearOp::SemUseLinear(slot) => {                     if !has(in live, slot)` | `SemLinearOp::SemUseLinear(slot) => {                     if has(in live, slot)` | 3 |
| `check_and_observe` | `if has(in used, slot)` | `if !has(in used, slot)` | 3 |
| `check_and_observe` | `return LinearIrCheck::LinIrDoubleUse(bi, slot);` | `return LinearIrCheck::LinIrKillWithoutUse(bi, slot);` | 9 |
| `check_and_observe` | `if !has(in live, slot) \|\| !has(in used, slot)` | `if !has(in live, slot) && !has(in used, slot)` | 8 |
| `check_and_observe` | `flip(inout live, slot);                     flip(inout used, slot);` | `flip(inout used, slot);` | 3 |
| `check_and_observe` | `flip(inout live, slot);                     flip(inout used, slot);` | `flip(inout live, slot);` | 43 |
| `check_and_observe` | `if blk.returns` | `if !blk.returns` | 11 |
| `check_and_observe` | `word_at(in live.as_slice(), k) != word_at(in at_exit.as_slice(), k)` | `word_at(in live.as_slice(), k) == word_at(in at_exit.as_slice(), k)` | 2 |
| `check_and_observe` | `let _ = incoming.try_set(add(succ *% words, k), word_at(in live.as_slice(), k));` | `let _ = incoming.try_set(add(succ *% words, k), 0);` | 23 |
| `check_and_observe` | `let _ = incoming.try_set(add(succ *% words, k), word_at(in live.as_slice(), k));` | `let _ = incoming.try_set(k, word_at(in live.as_slice(), k));` | 23 |
| `check_and_observe` | `u64_at(in incoming, add(succ *% words, k))                         != word_at(in live.as_slice(), k)` | `u64_at(in incoming, add(succ *% words, k))                         == word_at(in live.as_slice(), k)` | 26 |
| `check_and_observe` | `return LinearIrCheck::LinIrBranchJoinImbalance(succ);` | `return LinearIrCheck::LinIrBranchJoinImbalance(bi);` | 27 |
| `check_and_observe` | `let succ = succs.try_get(add(blk.succ_start, s)).unwrap_or(n);` | `let succ = succs.try_get(add(blk.succ_start, s)).unwrap_or(0);` | 91 (also 92 isolated) |
| `check_and_observe` | `for s in 0..blk.succ_count` | `for s in 0..0u64` | 23 |
| `check_and_observe` | `for k in 0..blk.op_count` | `for k in 0..0u64` | 2 |
| `check_and_observe` | `let op = match ops.try_get(add(blk.op_start, k))` | `let op = match ops.try_get(k)` | 23 |
| `check_and_observe` | `let succ = succs.try_get(add(blk.succ_start, s)).unwrap_or(n);` | `let succ = succs.try_get(s).unwrap_or(n);` | 26 |

Whitespace in the mutation table is folded for readability; select the exact matching statement in the named production definition.

## Exact complete replay fixture

```vesper
pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn inc(value: u64) -> u64 {
    value +% 1
}

pub fn u64_at(in seq: ChunkSeq[u64], i: u64) -> u64 {
    match seq.try_get(i) {
        Option::Some(value) => value,
        Option::None => 0,
    }
}

pub copy enum SemLinearOp {
    SemBindLinear(u32),
    // A borrow of a place, which must still own its value.
    SemBorrowLinear(u32),
    SemUseLinear(u32),
    SemKillLinear(u32),
    // Read the incoming set at a suspension without changing ownership.
    SemObserveLinear,
}

pub copy struct LinearCfgBlock {
    // ops[op_start..op_start+op_count]
    op_start: u64,
    op_count: u64,
    // succs[succ_start..succ_start+succ_count]
    succ_start: u64,
    succ_count: u64,
    // Whether the function returns at the end of the block.
    returns: bool,
}

pub copy enum LinearIrCheck {
    LinIrBalanced,
    LinIrUseWithoutLive(u64, u32),
    LinIrDoubleUse(u64, u32),
    LinIrKillWithoutUse(u64, u32),
    LinIrBindOverLive(u64, u32),
    LinIrBranchJoinImbalance(u64),
    LinIrUnbalancedAtReturn(u64),
}

const SLOTS_PER_WORD: u64 = 64;

fn word_at(in set: Slice[u64], i: u64) -> u64 {
    set.try_get(i).unwrap_or(0)
}

fn slot_word(slot: u32) -> u64 {
    widen_u64(slot) / SLOTS_PER_WORD
}

fn slot_mask(slot: u32) -> u64 {
    wrapping_shl_u64(1, wrapping_u32(widen_u64(slot) % SLOTS_PER_WORD))
}

fn has(in set: ChunkSeq[u64], slot: u32) -> bool {
    (word_at(in set.as_slice(), slot_word(slot)) & slot_mask(slot)) != 0
}

fn flip(inout set: ChunkSeq[u64], slot: u32) {
    let at = slot_word(slot);
    let old = word_at(in set.as_slice(), at);
    let _ = set.try_set(at, old ^ slot_mask(slot));
}

fn set_of(words: u64, in slots: Slice[u32]) -> ChunkSeq[u64] {
    let mut set: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    set.resize(words, 0);
    for i in 0..slots.len() {
        let slot = slots.try_get(i).unwrap_or(0);
        if !has(in set, slot) {
            flip(inout set, slot);
        }
    }
    set
}

pub fn verify_semantic_linear_cfg(
    in blocks: Slice[LinearCfgBlock],
    in succs: Slice[u64],
    in ops: Slice[SemLinearOp],
    slots: u64,
    in entry: Slice[u32],
    in exit: Slice[u32],
) -> LinearIrCheck {
    let mut observed = ChunkSeq::new[u64]();
    check_and_observe(in blocks, in succs, in ops, slots, in entry, in exit, inout observed)
}

fn check_and_observe(
    in blocks: Slice[LinearCfgBlock],
    in succs: Slice[u64],
    in ops: Slice[SemLinearOp],
    slots: u64,
    in entry: Slice[u32],
    in exit: Slice[u32],
    inout observed: ChunkSeq[u64],
) -> LinearIrCheck {
    let n = blocks.len();
    if n == 0 {
        return LinearIrCheck::LinIrBalanced;
    }
    let words = add(slots, SLOTS_PER_WORD -% 1) / SLOTS_PER_WORD;
    let at_exit = set_of(words, in exit);
    let entry_live = set_of(words, in entry);
    let mut visited: ChunkSeq[bool] = ChunkSeq::with_capacity[bool](n);
    visited.resize(n, false);
    let mut incoming: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n *% words);
    incoming.resize(n *% words, 0);
    for k in 0..words {
        let _ = incoming.try_set(k, word_at(in entry_live.as_slice(), k));
    }
    let mut live: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    live.resize(words, 0);
    let mut used: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](words);
    used.resize(words, 0);
    let _ = visited.try_set(0, true);
    let mut queue: ChunkSeq[u64] = ChunkSeq::with_capacity[u64](n);
    // Each block enters the worklist at most once, on its first visit.
    queue.resize(n, 0);
    let mut tail: u64 = 1;
    let mut head: u64 = 0;
    while head < tail {
        let bi = u64_at(in queue, head);
        head = inc(head);
        let blk = match blocks.try_get(bi) {
            Option::Some(b) => b,
            Option::None => continue,
        };
        for k in 0..words {
            let _ = live.try_set(k, u64_at(in incoming, add(bi *% words, k)));
            let _ = used.try_set(k, 0);
        }
        for k in 0..blk.op_count {
            let op = match ops.try_get(add(blk.op_start, k)) {
                Option::Some(o) => o,
                Option::None => continue,
            };
            match op {
                SemLinearOp::SemObserveLinear => {
                    observed.clear();
                    observed.extend(in live.as_slice());
                },
                SemLinearOp::SemBindLinear(slot) => {
                    if has(in live, slot) {
                        return LinearIrCheck::LinIrBindOverLive(bi, slot);
                    }
                    flip(inout live, slot);
                },
                SemLinearOp::SemBorrowLinear(slot) => {
                    if !has(in live, slot) {
                        return LinearIrCheck::LinIrUseWithoutLive(bi, slot);
                    }
                },
                SemLinearOp::SemUseLinear(slot) => {
                    if !has(in live, slot) {
                        return LinearIrCheck::LinIrUseWithoutLive(bi, slot);
                    }
                    if has(in used, slot) {
                        return LinearIrCheck::LinIrDoubleUse(bi, slot);
                    }
                    flip(inout used, slot);
                },
                SemLinearOp::SemKillLinear(slot) => {
                    if !has(in live, slot) || !has(in used, slot) {
                        return LinearIrCheck::LinIrKillWithoutUse(bi, slot);
                    }
                    flip(inout live, slot);
                    flip(inout used, slot);
                },
            }
        }
        if blk.returns {
            for k in 0..words {
                if word_at(in live.as_slice(), k) != word_at(in at_exit.as_slice(), k) {
                    return LinearIrCheck::LinIrUnbalancedAtReturn(bi);
                }
            }
        }
        for s in 0..blk.succ_count {
            let succ = succs.try_get(add(blk.succ_start, s)).unwrap_or(n);
            if succ >= n {
                continue;
            }
            if !visited.try_get(succ).unwrap_or(false) {
                let _ = visited.try_set(succ, true);
                for k in 0..words {
                    let _ = incoming.try_set(add(succ *% words, k), word_at(in live.as_slice(), k));
                }
                let _ = queue.try_set(tail, succ);
                tail = inc(tail);
            } else {
                for k in 0..words {
                    if u64_at(in incoming, add(succ *% words, k))
                        != word_at(in live.as_slice(), k)
                    {
                        return LinearIrCheck::LinIrBranchJoinImbalance(succ);
                    }
                }
            }
        }
    }
    LinearIrCheck::LinIrBalanced
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}


fn push_check(inout result:ChunkSeq[u64], check:LinearIrCheck) {
    match check {
        LinearIrCheck::LinIrBalanced => {result.push(0);result.push(0);result.push(0);},
        LinearIrCheck::LinIrUseWithoutLive(b,s) => {result.push(1);result.push(b);result.push(widen_u64(s));},
        LinearIrCheck::LinIrDoubleUse(b,s) => {result.push(2);result.push(b);result.push(widen_u64(s));},
        LinearIrCheck::LinIrKillWithoutUse(b,s) => {result.push(3);result.push(b);result.push(widen_u64(s));},
        LinearIrCheck::LinIrBindOverLive(b,s) => {result.push(4);result.push(b);result.push(widen_u64(s));},
        LinearIrCheck::LinIrBranchJoinImbalance(b) => {result.push(5);result.push(b);result.push(0);},
        LinearIrCheck::LinIrUnbalancedAtReturn(b) => {result.push(6);result.push(b);result.push(0);},
    }
}
fn observe(in raw:ChunkSeq[u64])->ChunkSeq[u64] {
    let slots=u64_at(in raw,0);
    let nb=u64_at(in raw,1);
    let ns=u64_at(in raw,2);
    let no=u64_at(in raw,3);
    let ne=u64_at(in raw,4);
    let nx=u64_at(in raw,5);
    let nv=u64_at(in raw,6);
    let mut pos:u64=7;
    let mut blocks=ChunkSeq::new[LinearCfgBlock]();
    for i in 0..nb {
        blocks.push(LinearCfgBlock{op_start:u64_at(in raw,pos),op_count:u64_at(in raw,pos+%1),succ_start:u64_at(in raw,pos+%2),succ_count:u64_at(in raw,pos+%3),returns:u64_at(in raw,pos+%4)!=0});
        pos=pos+%5;
    }
    let mut succs=ChunkSeq::new[u64]();
    for i in 0..ns {succs.push(u64_at(in raw,pos));pos=inc(pos);}
    let mut ops=ChunkSeq::new[SemLinearOp]();
    for i in 0..no {
        let kind=u64_at(in raw,pos);let slot=wrapping_u32(u64_at(in raw,pos+%1));pos=pos+%2;
        let op=match kind {
            0=>SemLinearOp::SemBindLinear(slot),
            1=>SemLinearOp::SemBorrowLinear(slot),
            2=>SemLinearOp::SemUseLinear(slot),
            3=>SemLinearOp::SemKillLinear(slot),
            _=>SemLinearOp::SemObserveLinear,
        };
        ops.push(op);
    }
    let mut entry=ChunkSeq::new[u32]();
    for i in 0..ne {entry.push(wrapping_u32(u64_at(in raw,pos)));pos=inc(pos);}
    let mut exit=ChunkSeq::new[u32]();
    for i in 0..nx {exit.push(wrapping_u32(u64_at(in raw,pos)));pos=inc(pos);}
    let mut observations=ChunkSeq::new[u64]();
    for i in 0..nv {observations.push(u64_at(in raw,pos));pos=inc(pos);}
    let actual=check_and_observe(in blocks.as_slice(),in succs.as_slice(),in ops.as_slice(),slots,in entry.as_slice(),in exit.as_slice(),inout observations);
    let ordinary=verify_semantic_linear_cfg(in blocks.as_slice(),in succs.as_slice(),in ops.as_slice(),slots,in entry.as_slice(),in exit.as_slice());
    let mut result=ChunkSeq::new[u64]();
    push_check(inout result,actual);
    result.push(observations.len());
    result.extend(in observations.as_slice());
    push_check(inout result,ordinary);
    result
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}

// case 0: empty CFG retains observation
fn case_0()->bool {
    let words=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: empty return
fn case_1()->bool {
    let words=words_from_hex("000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: one borrowed live
fn case_2()->bool {
    let words=words_from_hex("010000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: consume entry
fn case_3()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000300000000000000010000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000003000000000000000000000000000000040000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: bind borrow use kill
fn case_4()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000500000000000000000000000000000000000000000000000200000000000000000000000000000005000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: borrow missing
fn case_5()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: use missing
fn case_6()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: kill missing
fn case_7()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000003000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: kill live not used
fn case_8()->bool {
    let words=words_from_hex("010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000030000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: double consume
fn case_9()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000002000000000000000100000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0200000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000020000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: bind live
fn case_10()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: return live mismatch
fn case_11()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: missing required return
fn case_12()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: borrow after use still live
fn case_13()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000003000000000000000100000000000000010000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: rebind after kill
fn case_14()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000400000000000000010000000000000001000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: two slots distinct
fn case_15()->bool {
    let words=words_from_hex("02000000000000000100000000000000000000000000000004000000000000000200000000000000010000000000000002000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000400000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: duplicate entry/exit set
fn case_16()->bool {
    let words=words_from_hex("02000000000000000100000000000000000000000000000001000000000000000300000000000000030000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000300000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: last observation replaces earlier
fn case_17()->bool {
    let words=words_from_hex("03000000000000000100000000000000000000000000000005000000000000000100000000000000030000000000000002000000000000000000000000000000050000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000000000000000000000200000000000000040000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000700000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: observation survives later fault
fn case_18()->bool {
    let words=words_from_hex("03000000000000000100000000000000000000000000000004000000000000000100000000000000020000000000000002000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000003000000000000000100000000000000000000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("03000000000000000000000000000000010000000000000001000000000000000300000000000000030000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 19: bit boundaries
fn case_19()->bool {
    let words=words_from_hex("8100000000000000010000000000000000000000000000000700000000000000040000000000000003000000000000000200000000000000000000000000000007000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000002000000000000003f0000000000000003000000000000003f000000000000000200000000000000400000000000000003000000000000004000000000000000000000000000000041000000000000000400000000000000000000000000000000000000000000003f0000000000000040000000000000008000000000000000000000000000000041000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000300000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: bit 63 distinct
fn case_20()->bool {
    let words=words_from_hex("40000000000000000100000000000000000000000000000002000000000000000100000000000000010000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000001000000000000003f00000000000000040000000000000000000000000000003f000000000000003f00000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000080000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: multiword last bit
fn case_21()->bool {
    let words=words_from_hex("80000000000000000100000000000000000000000000000002000000000000000200000000000000030000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000007f000000000000000400000000000000000000000000000000000000000000004000000000000000000000000000000040000000000000007f00000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000020000000000000001000000000000000100000000000080000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: empty slots observation
fn case_22()->bool {
    let words=words_from_hex("00000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: linear two blocks
fn case_23()->bool {
    let words=words_from_hex("020000000000000002000000000000000100000000000000040000000000000001000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000003000000000000000100000000000000000000000000000001000000000000000100000000000000040000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000040000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 24: use resets by block
fn case_24()->bool {
    let words=words_from_hex("01000000000000000200000000000000010000000000000002000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000010000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: second block repeated use permitted with reset
fn case_25()->bool {
    let words=words_from_hex("0100000000000000020000000000000001000000000000000300000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000001000000000000000200000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 26: diamond equal live state
fn case_26()->bool {
    let words=words_from_hex("02000000000000000400000000000000040000000000000005000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000001000000000000000300000000000000010000000000000000000000000000000200000000000000030000000000000004000000000000000000000000000000010000000000000001000000000000000200000000000000030000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 27: diamond inconsistent join
fn case_27()->bool {
    let words=words_from_hex("020000000000000004000000000000000400000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000100000000000000000000000000000003000000000000000100000000000000000000000000000001000000000000000000000000000000040000000000000000000000000000000100000000000000010000000000000002000000000000000300000000000000030000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0500000000000000030000000000000000000000000000000200000000000000db030000000000008e02000000000000050000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: diamond return fault precedence
fn case_28()->bool {
    let words=words_from_hex("0200000000000000030000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000010000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 29: diamond swapped queue first fault
fn case_29()->bool {
    let words=words_from_hex("0200000000000000030000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000010000000000000001000000000000000100000000000000020000000000000000000000000000000100000000000000020000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000020000000000000001000000000000000200000000000000db030000000000008e02000000000000010000000000000002000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 30: identical duplicate successor
fn case_30()->bool {
    let words=words_from_hex("020000000000000002000000000000000200000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000003000000000000000200000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000040000000000000000000000000000000200000000000000010000000000000003000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: self-loop stable
fn case_31()->bool {
    let words=words_from_hex("0200000000000000010000000000000001000000000000000200000000000000010000000000000001000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: self-loop changes live
fn case_32()->bool {
    let words=words_from_hex("020000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0500000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000050000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 33: two-block loop invariant
fn case_33()->bool {
    let words=words_from_hex("020000000000000002000000000000000200000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000003000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000000300000000000000010000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 34: two-block loop inconsistent
fn case_34()->bool {
    let words=words_from_hex("02000000000000000200000000000000020000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("05000000000000000000000000000000000000000000000001000000000000000200000000000000050000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 35: unreachable bad block ignored
fn case_35()->bool {
    let words=words_from_hex("0200000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000003000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 36: out-of-range edge ignored
fn case_36()->bool {
    let words=words_from_hex("020000000000000002000000000000000200000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000001000000000000000500000000000000010000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 37: missing successor ignored
fn case_37()->bool {
    let words=words_from_hex("02000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 38: missing instruction ignored
fn case_38()->bool {
    let words=words_from_hex("02000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000000000000000000010000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 39: return checked before edges
fn case_39()->bool {
    let words=words_from_hex("020000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 40: multiword branch differing high
fn case_40()->bool {
    let words=words_from_hex("810000000000000004000000000000000400000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000200000000000000010000000000000000000000000000000100000000000000000000000000000003000000000000000100000000000000000000000000000001000000000000000000000000000000040000000000000000000000000000000100000000000000010000000000000002000000000000000300000000000000030000000000000000000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0500000000000000030000000000000000000000000000000200000000000000db030000000000008e02000000000000050000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 41: multiword equality join
fn case_41()->bool {
    let words=words_from_hex("8100000000000000040000000000000004000000000000000700000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000020000000000000002000000000000000100000000000000000000000000000002000000000000000200000000000000030000000000000001000000000000000000000000000000040000000000000003000000000000000400000000000000000000000000000001000000000000000100000000000000020000000000000003000000000000000300000000000000000000000000000080000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000080000000000000000400000000000000000000000000000002000000000000004000000000000000030000000000000040000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000300000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 42: nonreturn live accepted
fn case_42()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 43: used survives until kill then resets
fn case_43()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000600000000000000010000000000000000000000000000000200000000000000000000000000000006000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000040000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 44: raw rounded slot
fn case_44()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000002000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000003f00000000000000040000000000000000000000000000003f00000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000080000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 45: raw out-of-storage bind has no write
fn case_45()->bool {
    let words=words_from_hex("0100000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000400000000000000004000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 46: raw out-of-storage borrow faults
fn case_46()->bool {
    let words=words_from_hex("01000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000040000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000004000000000000000");
    same_words(in actual,in expected)
}

// case 47: raw zero storage bind then use
fn case_47()->bool {
    let words=words_from_hex("0000000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 48: preserve initial on no observation
fn case_48()->bool {
    let words=words_from_hex("0200000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000007b00000000000000c8010000000000001503000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000003000000000000007b00000000000000c8010000000000001503000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 49: no initial observation
fn case_49()->bool {
    let words=words_from_hex("020000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 50: first observation clears previous
fn case_50()->bool {
    let words=words_from_hex("0200000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000400000000000000000000000000000001000000000000000100000000000000010000000000000002000000000000000300000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 51: generated finite CFG 0
fn case_51()->bool {
    let words=words_from_hex("01000000000000000200000000000000020000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000000000000010000000000000003000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 52: generated finite CFG 1
fn case_52()->bool {
    let words=words_from_hex("020000000000000002000000000000000400000000000000060000000000000000000000000000000300000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000030000000000000003000000000000000200000000000000020000000000000000000000000000000300000000000000030000000000000003000000000000000100000000000000040000000000000001000000000000000400000000000000010000000000000004000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000002000000000000000100000000000000010000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 53: generated finite CFG 2
fn case_53()->bool {
    let words=words_from_hex("03000000000000000400000000000000050000000000000008000000000000000100000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000200000000000000030000000000000001000000000000000000000000000000020000000000000004000000000000000400000000000000000000000000000001000000000000000600000000000000020000000000000004000000000000000100000000000000000000000000000005000000000000000500000000000000040000000000000005000000000000000400000000000000000000000000000001000000000000000400000000000000020000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000100000000000000020000000000000002000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 54: generated finite CFG 3
fn case_54()->bool {
    let words=words_from_hex("4100000000000000030000000000000007000000000000000a0000000000000001000000000000000400000000000000020000000000000000000000000000000200000000000000000000000000000001000000000000000100000000000000020000000000000004000000000000000100000000000000030000000000000000000000000000000600000000000000040000000000000004000000000000000300000000000000000000000000000001000000000000000300000000000000020000000000000002000000000000000200000000000000000000000000000001000000000000000200000000000000400000000000000002000000000000003f0000000000000003000000000000003f0000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000400000000000000003000000000000003f00000000000000020000000000000040000000000000000000000000000000400000000000000004000000000000003f000000000000000000000000000000000000000000000001000000000000003f000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000040000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000004000000000000000");
    same_words(in actual,in expected)
}

// case 55: generated finite CFG 4
fn case_55()->bool {
    let words=words_from_hex("8100000000000000010000000000000002000000000000000400000000000000010000000000000001000000000000000200000000000000000000000000000004000000000000000000000000000000020000000000000000000000000000000100000000000000010000000000000004000000000000003f0000000000000001000000000000004000000000000000000000000000000080000000000000000000000000000000800000000000000001000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000040000000000000000300000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000004000000000000000");
    same_words(in actual,in expected)
}

// case 56: generated finite CFG 5
fn case_56()->bool {
    let words=words_from_hex("01000000000000000500000000000000050000000000000009000000000000000100000000000000030000000000000002000000000000000000000000000000020000000000000000000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000001000000000000000000000000000000020000000000000004000000000000000200000000000000000000000000000000000000000000000600000000000000010000000000000002000000000000000300000000000000010000000000000007000000000000000200000000000000050000000000000000000000000000000000000000000000050000000000000002000000000000000200000000000000010000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 57: generated finite CFG 6
fn case_57()->bool {
    let words=words_from_hex("0200000000000000010000000000000000000000000000000400000000000000010000000000000001000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000004000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 58: generated finite CFG 7
fn case_58()->bool {
    let words=words_from_hex("03000000000000000200000000000000000000000000000001000000000000000200000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000020000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 59: generated finite CFG 8
fn case_59()->bool {
    let words=words_from_hex("4100000000000000040000000000000005000000000000000900000000000000010000000000000002000000000000000200000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000200000000000000010000000000000003000000000000000000000000000000000000000000000003000000000000000300000000000000030000000000000002000000000000000000000000000000060000000000000003000000000000000500000000000000000000000000000000000000000000000300000000000000040000000000000003000000000000000400000000000000050000000000000001000000000000000000000000000000020000000000000000000000000000000200000000000000010000000000000001000000000000000100000000000000030000000000000001000000000000000100000000000000400000000000000000000000000000003f000000000000000300000000000000000000000000000001000000000000003f00000000000000000000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000030000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 60: generated finite CFG 9
fn case_60()->bool {
    let words=words_from_hex("8100000000000000050000000000000004000000000000000b000000000000000000000000000000020000000000000002000000000000000000000000000000030000000000000000000000000000000000000000000000010000000000000003000000000000000100000000000000000000000000000000000000000000000100000000000000040000000000000004000000000000000000000000000000030000000000000001000000000000000800000000000000000000000000000003000000000000000100000000000000000000000000000008000000000000000300000000000000040000000000000000000000000000000100000000000000020000000000000004000000000000000300000000000000040000000000000002000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000004000000000000003f0000000000000001000000000000003f0000000000000000000000000000003f0000000000000004000000000000004000000000000000000000000000000040000000000000000400000000000000000000000000000004000000000000004000000000000000020000000000000040000000000000003f000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000001000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 61: generated finite CFG 10
fn case_61()->bool {
    let words=words_from_hex("01000000000000000200000000000000020000000000000004000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000300000000000000010000000000000001000000000000000100000000000000020000000000000002000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 62: generated finite CFG 11
fn case_62()->bool {
    let words=words_from_hex("0200000000000000010000000000000003000000000000000400000000000000040000000000000001000000000000000200000000000000000000000000000004000000000000000000000000000000030000000000000001000000000000000100000000000000010000000000000001000000000000000200000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 63: generated finite CFG 12
fn case_63()->bool {
    let words=words_from_hex("0300000000000000010000000000000002000000000000000000000000000000020000000000000003000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 64: generated finite CFG 13
fn case_64()->bool {
    let words=words_from_hex("410000000000000001000000000000000300000000000000010000000000000002000000000000000200000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000040000000000000000000000000000000400000000000000001000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 65: generated finite CFG 14
fn case_65()->bool {
    let words=words_from_hex("81000000000000000400000000000000040000000000000004000000000000000200000000000000030000000000000002000000000000000000000000000000020000000000000000000000000000000100000000000000010000000000000002000000000000000100000000000000010000000000000000000000000000000100000000000000030000000000000000000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000002000000000000000200000000000000010000000000000004000000000000000200000000000000040000000000000002000000000000000400000000000000400000000000000004000000000000003f00000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000003f00000000000000000000000000000001000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000300000000000000020000000000008000000000000000000000000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 66: generated finite CFG 15
fn case_66()->bool {
    let words=words_from_hex("010000000000000005000000000000000d00000000000000090000000000000003000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000003000000000000000100000000000000030000000000000000000000000000000300000000000000020000000000000001000000000000000300000000000000030000000000000005000000000000000300000000000000000000000000000006000000000000000100000000000000080000000000000003000000000000000100000000000000070000000000000002000000000000000b00000000000000020000000000000000000000000000000200000000000000040000000000000001000000000000000600000000000000020000000000000006000000000000000600000000000000000000000000000003000000000000000000000000000000030000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000300000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 67: generated finite CFG 16
fn case_67()->bool {
    let words=words_from_hex("0200000000000000010000000000000000000000000000000400000000000000020000000000000003000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200000000000000010000000000000004000000000000000000000000000000030000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("01000000000000000000000000000000010000000000000001000000000000000200000000000000010000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 68: generated finite CFG 17
fn case_68()->bool {
    let words=words_from_hex("03000000000000000100000000000000020000000000000002000000000000000300000000000000020000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000001000000000000000200000000000000000000000000000002000000000000000300000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000002000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000200000000000000");
    same_words(in actual,in expected)
}

// case 69: generated finite CFG 18
fn case_69()->bool {
    let words=words_from_hex("41000000000000000200000000000000040000000000000007000000000000000000000000000000040000000000000002000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000400000000000000030000000000000001000000000000000100000000000000010000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000040000000000000000200000000000000400000000000000002000000000000003f0000000000000003000000000000004000000000000000040000000000000000000000000000000100000000000000400000000000000001000000000000003f0000000000000040000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("010000000000000001000000000000003f000000000000000200000000000000db030000000000008e02000000000000010000000000000001000000000000003f00000000000000");
    same_words(in actual,in expected)
}

// case 70: generated finite CFG 19
fn case_70()->bool {
    let words=words_from_hex("8100000000000000040000000000000006000000000000000e000000000000000300000000000000010000000000000002000000000000000000000000000000030000000000000000000000000000000100000000000000010000000000000003000000000000000300000000000000010000000000000001000000000000000000000000000000060000000000000004000000000000000200000000000000010000000000000000000000000000000a00000000000000040000000000000003000000000000000300000000000000000000000000000002000000000000000200000000000000050000000000000002000000000000000100000000000000030000000000000003000000000000003f000000000000000300000000000000800000000000000003000000000000000000000000000000020000000000000040000000000000000100000000000000000000000000000004000000000000008000000000000000020000000000000080000000000000000000000000000000010000000000000002000000000000004000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000100000000000000040000000000000001000000000000000200000000000000010000000000000000000000000000003f0000000000000080000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("030000000000000000000000000000003f000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000003f00000000000000");
    same_words(in actual,in expected)
}

// case 71: generated finite CFG 20
fn case_71()->bool {
    let words=words_from_hex("010000000000000005000000000000000600000000000000090000000000000002000000000000000200000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000100000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000100000000000000030000000000000004000000000000000100000000000000010000000000000004000000000000000400000000000000050000000000000000000000000000000000000000000000080000000000000001000000000000000500000000000000010000000000000000000000000000000100000000000000030000000000000001000000000000000600000000000000010000000000000004000000000000000200000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000030000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 72: generated finite CFG 21
fn case_72()->bool {
    let words=words_from_hex("020000000000000002000000000000000300000000000000010000000000000003000000000000000200000000000000020000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000030000000000000000000000000000000300000000000000020000000000000003000000000000000200000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 73: generated finite CFG 22
fn case_73()->bool {
    let words=words_from_hex("0300000000000000020000000000000001000000000000000600000000000000020000000000000002000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000000000000020000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000030000000000000002000000000000000400000000000000010000000000000004000000000000000000000000000000020000000000000002000000000000000000000000000000020000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 74: generated finite CFG 23
fn case_74()->bool {
    let words=words_from_hex("410000000000000005000000000000000b000000000000000b000000000000000200000000000000010000000000000002000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000004000000000000000200000000000000010000000000000003000000000000000000000000000000060000000000000000000000000000000400000000000000030000000000000001000000000000000600000000000000020000000000000007000000000000000100000000000000000000000000000008000000000000000300000000000000080000000000000003000000000000000000000000000000060000000000000004000000000000000600000000000000010000000000000005000000000000000300000000000000010000000000000003000000000000000500000000000000050000000000000000000000000000000300000000000000000000000000000003000000000000004000000000000000010000000000000040000000000000000000000000000000400000000000000001000000000000003f000000000000000200000000000000000000000000000000000000000000003f000000000000000300000000000000400000000000000003000000000000003f00000000000000040000000000000040000000000000000100000000000000010000000000000000000000000000003f000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 75: generated finite CFG 24
fn case_75()->bool {
    let words=words_from_hex("8100000000000000030000000000000005000000000000000500000000000000020000000000000002000000000000000200000000000000000000000000000003000000000000000000000000000000010000000000000001000000000000000300000000000000010000000000000001000000000000000100000000000000000000000000000004000000000000000100000000000000020000000000000003000000000000000100000000000000030000000000000001000000000000000100000000000000030000000000000002000000000000000200000000000000800000000000000004000000000000003f000000000000000400000000000000800000000000000003000000000000000100000000000000040000000000000080000000000000003f00000000000000400000000000000001000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0100000000000000000000000000000080000000000000000200000000000000db030000000000008e02000000000000010000000000000000000000000000008000000000000000");
    same_words(in actual,in expected)
}

// case 76: generated finite CFG 25
fn case_76()->bool {
    let words=words_from_hex("010000000000000005000000000000000a00000000000000090000000000000002000000000000000200000000000000020000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000030000000000000002000000000000000200000000000000020000000000000000000000000000000500000000000000000000000000000004000000000000000300000000000000010000000000000005000000000000000300000000000000070000000000000003000000000000000100000000000000080000000000000001000000000000000a000000000000000000000000000000010000000000000003000000000000000500000000000000060000000000000001000000000000000300000000000000050000000000000004000000000000000400000000000000050000000000000006000000000000000100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000400000000000000000000000000000003000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("01000000000000000300000000000000000000000000000001000000000000000000000000000000010000000000000003000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 77: generated finite CFG 26
fn case_77()->bool {
    let words=words_from_hex("0200000000000000050000000000000007000000000000000600000000000000020000000000000002000000000000000200000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000010000000000000002000000000000000100000000000000000000000000000002000000000000000000000000000000030000000000000000000000000000000100000000000000020000000000000002000000000000000300000000000000030000000000000001000000000000000400000000000000020000000000000006000000000000000100000000000000010000000000000003000000000000000000000000000000040000000000000002000000000000000300000000000000010000000000000002000000000000000200000000000000010000000000000002000000000000000100000000000000040000000000000000000000000000000400000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 78: generated finite CFG 27
fn case_78()->bool {
    let words=words_from_hex("030000000000000005000000000000000600000000000000080000000000000002000000000000000100000000000000020000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000002000000000000000000000000000000000000000000000001000000000000000400000000000000030000000000000000000000000000000200000000000000010000000000000007000000000000000000000000000000020000000000000002000000000000000000000000000000070000000000000001000000000000000400000000000000020000000000000000000000000000000100000000000000000000000000000004000000000000000500000000000000010000000000000003000000000000000300000000000000000000000000000000000000000000000100000000000000010000000000000002000000000000000000000000000000010000000000000003000000000000000200000000000000040000000000000000000000000000000200000000000000000000000000000000000000000000000100000000000000000000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 79: generated finite CFG 28
fn case_79()->bool {
    let words=words_from_hex("41000000000000000200000000000000040000000000000006000000000000000000000000000000020000000000000002000000000000000000000000000000040000000000000000000000000000000300000000000000000000000000000004000000000000000200000000000000030000000000000001000000000000000000000000000000020000000000000000000000000000000200000000000000010000000000000003000000000000000100000000000000020000000000000040000000000000000100000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200000000000000400000000000000001000000000000003f00000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000001000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 80: generated finite CFG 29
fn case_80()->bool {
    let words=words_from_hex("81000000000000000200000000000000060000000000000000000000000000000100000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000020000000000000001000000000000000100000000000000010000000000000002000000000000000200000000000000400000000000000001000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 81: generated finite CFG 30
fn case_81()->bool {
    let words=words_from_hex("0100000000000000030000000000000006000000000000000400000000000000040000000000000003000000000000000200000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000030000000000000002000000000000000100000000000000010000000000000004000000000000000000000000000000030000000000000003000000000000000100000000000000010000000000000002000000000000000100000000000000030000000000000001000000000000000400000000000000030000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0300000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 82: generated finite CFG 31
fn case_82()->bool {
    let words=words_from_hex("0200000000000000020000000000000000000000000000000400000000000000020000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000020000000000000001000000000000000400000000000000000000000000000002000000000000000100000000000000000000000000000001000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 83: generated finite CFG 32
fn case_83()->bool {
    let words=words_from_hex("0300000000000000050000000000000005000000000000000a00000000000000010000000000000003000000000000000200000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000100000000000000040000000000000002000000000000000000000000000000000000000000000005000000000000000200000000000000020000000000000001000000000000000000000000000000070000000000000001000000000000000300000000000000000000000000000001000000000000000800000000000000020000000000000003000000000000000200000000000000000000000000000006000000000000000000000000000000010000000000000000000000000000000600000000000000010000000000000002000000000000000000000000000000020000000000000004000000000000000200000000000000030000000000000002000000000000000100000000000000010000000000000004000000000000000000000000000000030000000000000002000000000000000300000000000000010000000000000000000000000000000200000000000000020000000000000002000000000000000200000000000000010000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 84: generated finite CFG 33
fn case_84()->bool {
    let words=words_from_hex("410000000000000005000000000000000b0000000000000003000000000000000100000000000000020000000000000002000000000000000000000000000000010000000000000000000000000000000300000000000000010000000000000001000000000000000000000000000000030000000000000003000000000000000100000000000000010000000000000002000000000000000600000000000000030000000000000000000000000000000300000000000000000000000000000009000000000000000000000000000000010000000000000003000000000000000000000000000000090000000000000002000000000000000000000000000000000000000000000005000000000000000500000000000000040000000000000002000000000000000300000000000000030000000000000004000000000000000600000000000000000000000000000005000000000000000100000000000000400000000000000003000000000000003f0000000000000004000000000000003f00000000000000400000000000000001000000000000003f00000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0600000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 85: generated finite CFG 34
fn case_85()->bool {
    let words=words_from_hex("8100000000000000020000000000000001000000000000000000000000000000020000000000000002000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000003000000000000000100000000000000800000000000000000000000000000000100000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 86: generated finite CFG 35
fn case_86()->bool {
    let words=words_from_hex("010000000000000001000000000000000300000000000000010000000000000002000000000000000200000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 87: generated finite CFG 36
fn case_87()->bool {
    let words=words_from_hex("020000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000001000000000000000000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000db030000000000008e02000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 88: generated finite CFG 37
fn case_88()->bool {
    let words=words_from_hex("030000000000000001000000000000000300000000000000010000000000000003000000000000000100000000000000020000000000000000000000000000000100000000000000000000000000000003000000000000000000000000000000020000000000000002000000000000000200000000000000040000000000000002000000000000000000000000000000010000000000000002000000000000000200000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000700000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 89: generated finite CFG 38
fn case_89()->bool {
    let words=words_from_hex("410000000000000005000000000000000a000000000000000d000000000000000100000000000000030000000000000002000000000000000000000000000000020000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000001000000000000000000000000000000030000000000000002000000000000000300000000000000030000000000000001000000000000000500000000000000040000000000000006000000000000000100000000000000010000000000000009000000000000000400000000000000070000000000000003000000000000000000000000000000040000000000000004000000000000000200000000000000030000000000000003000000000000000400000000000000040000000000000001000000000000000500000000000000050000000000000004000000000000000000000000000000040000000000000040000000000000000300000000000000010000000000000001000000000000000000000000000000040000000000000000000000000000000200000000000000000000000000000000000000000000003f0000000000000004000000000000003f00000000000000040000000000000000000000000000000100000000000000010000000000000001000000000000004000000000000000030000000000000001000000000000000000000000000000000000000000000001000000000000003f0000000000000040000000000000004000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("060000000000000000000000000000000000000000000000020000000000000002000000000000000000000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 90: generated finite CFG 39
fn case_90()->bool {
    let words=words_from_hex("810000000000000005000000000000000700000000000000070000000000000003000000000000000200000000000000020000000000000000000000000000000200000000000000000000000000000003000000000000000000000000000000020000000000000000000000000000000300000000000000000000000000000000000000000000000200000000000000030000000000000003000000000000000200000000000000010000000000000005000000000000000100000000000000050000000000000000000000000000000000000000000000060000000000000001000000000000000500000000000000020000000000000001000000000000000000000000000000030000000000000000000000000000000100000000000000030000000000000001000000000000000300000000000000010000000000000040000000000000000000000000000000010000000000000003000000000000003f000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000010000000000000001000000000000003f00000000000000400000000000000001000000000000008000000000000000db030000000000008e02000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0400000000000000000000000000000001000000000000000200000000000000db030000000000008e02000000000000040000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 91: missing successor from changed later block slot 1
fn case_91()->bool {
    let words=words_from_hex("02000000000000000200000000000000010000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000040000000000000000000000000000000903000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 92: missing successor from changed later block slot 128
fn case_92()->bool {
    let words=words_from_hex("81000000000000000200000000000000010000000000000002000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000008000000000000000040000000000000000000000000000002b02000000000000bc01000000000000");
    let actual=observe(in words);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

fn main()->u64 {
if !case_0(){return 100;}
if !case_1(){return 101;}
if !case_2(){return 102;}
if !case_3(){return 103;}
if !case_4(){return 104;}
if !case_5(){return 105;}
if !case_6(){return 106;}
if !case_7(){return 107;}
if !case_8(){return 108;}
if !case_9(){return 109;}
if !case_10(){return 110;}
if !case_11(){return 111;}
if !case_12(){return 112;}
if !case_13(){return 113;}
if !case_14(){return 114;}
if !case_15(){return 115;}
if !case_16(){return 116;}
if !case_17(){return 117;}
if !case_18(){return 118;}
if !case_19(){return 119;}
if !case_20(){return 120;}
if !case_21(){return 121;}
if !case_22(){return 122;}
if !case_23(){return 123;}
if !case_24(){return 124;}
if !case_25(){return 125;}
if !case_26(){return 126;}
if !case_27(){return 127;}
if !case_28(){return 128;}
if !case_29(){return 129;}
if !case_30(){return 130;}
if !case_31(){return 131;}
if !case_32(){return 132;}
if !case_33(){return 133;}
if !case_34(){return 134;}
if !case_35(){return 135;}
if !case_36(){return 136;}
if !case_37(){return 137;}
if !case_38(){return 138;}
if !case_39(){return 139;}
if !case_40(){return 140;}
if !case_41(){return 141;}
if !case_42(){return 142;}
if !case_43(){return 143;}
if !case_44(){return 144;}
if !case_45(){return 145;}
if !case_46(){return 146;}
if !case_47(){return 147;}
if !case_48(){return 148;}
if !case_49(){return 149;}
if !case_50(){return 150;}
if !case_51(){return 151;}
if !case_52(){return 152;}
if !case_53(){return 153;}
if !case_54(){return 154;}
if !case_55(){return 155;}
if !case_56(){return 156;}
if !case_57(){return 157;}
if !case_58(){return 158;}
if !case_59(){return 159;}
if !case_60(){return 160;}
if !case_61(){return 161;}
if !case_62(){return 162;}
if !case_63(){return 163;}
if !case_64(){return 164;}
if !case_65(){return 165;}
if !case_66(){return 166;}
if !case_67(){return 167;}
if !case_68(){return 168;}
if !case_69(){return 169;}
if !case_70(){return 170;}
if !case_71(){return 171;}
if !case_72(){return 172;}
if !case_73(){return 173;}
if !case_74(){return 174;}
if !case_75(){return 175;}
if !case_76(){return 176;}
if !case_77(){return 177;}
if !case_78(){return 178;}
if !case_79(){return 179;}
if !case_80(){return 180;}
if !case_81(){return 181;}
if !case_82(){return 182;}
if !case_83(){return 183;}
if !case_84(){return 184;}
if !case_85(){return 185;}
if !case_86(){return 186;}
if !case_87(){return 187;}
if !case_88(){return 188;}
if !case_89(){return 189;}
if !case_90(){return 190;}
if !case_91(){return 191;}
if !case_92(){return 192;}
42
}

```
