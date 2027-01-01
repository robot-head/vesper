# Declaration-local E0300/E0301 admission replay (Chapter 1 item 7)

This extension composes the existing canonical producer replay with the
actual declaration admission prefix of `projections_sound`, from
`let param = ck.param(widen_u64(p));` through the finite nested overlap
loop, exact main `3992a8b5a015c95759ac22b2f95da9dfec8a0957`,
`packages/vesper-check-diagnostics/src/projections.ves` lines 734–767,
blob `adc73ca1bf06af512080977864bcf2743769aa68`.
The prefix is copied unchanged, with the function's final return set to
true at this cut; the remainder of the actual checker is **not** extracted.
Its completion is necessary on every production true return, not sufficient
for full checker acceptance. `SoundCk` is an explicit supplied parameter and
typed path-fact adapter. The actual field/column resolver, mixed-type
linear/tiled rejection, name-use/copy/reborrow/shared-write/receiver forwarding
checks and diagnostic collection are not supplied by this proof.

The exact production `overlaps` and the complete pure
`projection_paths_overlap`/symbol functions are copied from locked main
`packages/vesper-check-diagnostics/src/projection_transfer.ves` blob
`8b5d823e3c46240aad36ee078158d7e617615e10`. The already-merged main
`ProjectionCorrespondence.lean` blob
`61759734bd627c6751b5e580825621297bebd91e` is replayed through
`replay_prefix` by omitting its unrelated model-import/tail and replacing only
the import of its freshly emitted module; no proof body is rewritten.

The 38 new independent kernel statements (17 symbolic, 21 concrete) use
the normal emitted total fuel functions:

- successful `declared_path` at arbitrary fuel returns the actual ordered
  symbol array, exactly the earlier canonical `declaredRow`;
- an arbitrary successful false overlap contains a distinguishing shared
  symbol; neither path is a prefix of the other;
- strong induction on emitted fuel and both mutually recursive actual
  admission loops derives **every** earlier/later pair's nonoverlap. No
  separate pair oracle is supplied. The word increment is nonwrapping inside
  the actual bound. Array path length is derived from source row length;
- `declaration_admission_pairwise` obtains the canonical declaration
  `List.Pairwise` directly from a successful exact prefix, with finite formal
  span lookup bound `9 * params.size + 6 ≤ fuel`;
- `validation_step_admitted_argument` supplies that Pairwise proof to the
  existing actual validation/permutation chain instead of separately assuming
  nonoverlap. Same selected **formal** identity between the supplied
  `SoundCk` and canonical argument resolver remains explicit. Source row
  binding/type/field resolution and lowered physical root identity remain
  separate.
- A repeated path rejects even if modes differ, as do both prefix directions.
  Distinct suffixes after a shared first field pass. A third branch overlapping
  the first or second rejects. Two separate formal declarations may contain
  identical paths, as tested. This is not cross-formal alias separation:
  distinct real roots/occurrences and physical path meanings require independent
  source-to-lowered-root and heap correspondence.

The 21 independent source fixture expected booleans appear in the exact
source and the corresponding Lean observations. Cases 17 (same symbol in
different formal declarations) and 20 (invalid projection producer) explicitly
demonstrate boundaries of this prefix. Main producer validity and the full
checker remain separate.

## Exact runtime and kernel evidence

Pinned CLI SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`;
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`, trust=0.
Exact expanded source SHA256
`5ccdc4a0758e89056caeb97ae0e46ace74a7fc2ff9248fb9b6e604057d7bd717`;
normal emitted Lean SHA256
`60460f75d3942b78cba2da5b1dd109365a2d11f7575b2deb128b13ce79e3d6de`
(1,647,962 bytes).

All prior 160 distinct kernel statements rechecked on this expanded emission.
With the 38 new statements: **198** distinct statements, all checked with
only standard axioms `propext`, `Classical.choice`, `Quot.sound` as applicable;
zero errors/warnings/sorry. The 13 namespace-only duplicate prior
permutation statements and the already-merged overlap theorem are replayed
but excluded from the 198 count. The previous 28 runtime cases and new 21
each had check[], evaluator value42 and Linux-native exit42. No JIT/hosted
CI/full compilation claim.

Five genuine source mutations in the isolated declaration prefix were checked
and built successfully, and changed both actual evaluator and native output
against the unchanged oracle:

| Replacement in declaration_admission only | Evaluator/native |
| --- | --- |
| `if overlaps(in path, in earlier) {` → `if false {` | 100 |
| `for j in 0..k {` → `for j in 1..k {` | 100 |
| overlap condition → `if path.len() == earlier.len() && overlaps(in path, in earlier) {` | 102 |
| overlap condition → `if u32_at(in path, 0) == u32_at(in earlier, 0) {` | 104 |
| overlap condition → `if j +% 1 == k && overlaps(in path, in earlier) {` | 106 |

Mutants are runtime-only in this extension; older separately kernel-rechecked
mutant emissions remain historical evidence. In particular the adjacent-only
mutation is caught by the third branch overlapping the nonadjacent first.

## Reproduction

Use the prior replay's exact source concatenation and pins. In its scratch
directory, `replay_final.ves` is the original 47,892-byte replay including its
final blank line. Append the source fragment below and rename the two main
entry points. The final blank line in this fragment is intentional.

```sh
awk '/^```vesper$/{p=1;next}/^```$/{p=0}p' \
  "$proofs/CanonicalProjectionSoundReplay.md" >sound_fragment.ves
cat replay_final.ves sound_fragment.ves |
  sed -e 's/^fn main() -> u64 {/fn original_main() -> u64 {/' \
      -e 's/^fn sound_main() -> u64 {/fn main() -> u64 {/' >replay.ves
sha256sum replay.ves
"$VESPER" check --json replay.ves
"$VESPER" run replay.ves --fuel 100000000
"$VESPER" build replay.ves -o replay
./replay # expected exit42
"$VESPER" emit replay.ves --emit lean >Extract.lean
sha256sum Extract.lean
"$LEAN" --trust=0 -o Extract.olean Extract.lean
# Previous exact modules and namespace-copy as specified in the primary replay.
# Compile/recheck them against this new Extract.olean.
# Main source proof prefix, no unmerged dependency:
awk '/^open Vesper.Metatheory.Places/{exit} {print}' \
  "$root/packages/vesper-check-diagnostics/ProjectionCorrespondence.lean" |
  sed -e 's/^import ProjectionExtracted$/import Extract/' \
      -e '/^import MetatheoryPlaces$/d' >ProjectionCorrespondenceLinked.lean
printf '\nend Vesper.ProjectionCorrespondence\n#print axioms Vesper.ProjectionCorrespondence.replay_prefix\n' >>ProjectionCorrespondenceLinked.lean
LEAN_PATH="$work" "$LEAN" --trust=0 -o ProjectionCorrespondenceLinked.olean ProjectionCorrespondenceLinked.lean
for name in SoundPairs SoundPathSuccess SoundOverlapSuccess SoundLoops SoundInner SoundAdmission SoundObservations; do
  cp "$proofs/CanonicalProjection${name}Proof.lean" "$name.lean"
  LEAN_PATH="$work" "$LEAN" --trust=0 -o "$name.olean" "$name.lean"
done
```

No production source, Rust, CI, manuscript gate, merge or claim of item 7
completion is changed.

## Exact source fragment

```vesper
// Extra isolated replay of declaration-local E0301 admission prefix.
// Supplied type/path facts, encoded as flat canonical symbol arrays.
pub copy struct PathFact { ty: u32, at: u64, len: u64, column: bool }
pub struct SoundCk { params: ChunkSeq[ParamSig], facts: ChunkSeq[PathFact], symbols: ChunkSeq[u32] }
impl SoundCk {
    pub fn param(in self, i: u64) -> ParamSig {
        self.params.try_get(i).unwrap_or(ParamSig { pass: 0, name: 0, ty: 0, projections: 0, start: 0, end: 0 })
    }
}
fn has_fact(in ck: SoundCk, ty: u32, in path: ChunkSeq[u32], column: bool) -> bool {
    for i in 0..ck.facts.len() {
        let f = ck.facts.try_get(i).unwrap_or(PathFact { ty: NONE32, at: 0, len: 0, column: false });
        if f.ty != ty || f.column != column || f.len != path.len() { continue; }
        let mut match_path = true;
        for j in 0..f.len {
            if ck.symbols.try_get(f.at +% j) != path.try_get(j) { match_path = false; break; }
        }
        if match_path { return true; }
    }
    false
}
fn field_path(inout ck: SoundCk, ty: u32, in path: ChunkSeq[u32]) -> Option[u32] {
    if has_fact(in ck, ty, in path, false) { Option::Some(ty) } else { Option::None }
}
fn column_path(in ck: SoundCk, ty: u32, in path: ChunkSeq[u32]) -> bool {
    has_fact(in ck, ty, in path, true)
}

// The path-prefix test used by projections.overlaps and hence the ownership
// checker's loans_overlap_across. Keep this module import-free so Lean
// extraction can replay the entire loop, not a transcription of it.
fn projection_symbol(in seq: Slice[u32], i: u64) -> u32 {
    seq.try_get(i).unwrap_or(0)
}

pub fn projection_paths_overlap(in a: Slice[u32], in b: Slice[u32]) -> bool {
    let shared = if a.len() < b.len() { a.len() } else { b.len() };
    for i in 0..shared {
        if projection_symbol(in a, i) != projection_symbol(in b, i) {
            return false;
        }
    }
    true
}

pub fn overlaps(in a: ChunkSeq[u32], in b: ChunkSeq[u32]) -> bool {
    projection_paths_overlap(in a.as_slice(), in b.as_slice())
}
pub fn declaration_admission(inout ck: SoundCk, in proj: Projections, p: u32) -> bool {
    let param = ck.param(widen_u64(p));
    let pi = projected_at(in proj, param.start, param.end);
    if pi == NONE64 {
        return false;
    }
    let count = path_count(in proj, pi);
    let mut mixed = false;
    for k in 0..count {
        let pass = path_pass(in proj, pi, k);
        if pass != param.pass {
            // The ordinary ownership walk already checks all mutable paths
            // of the parameter. Do not generalize this to moves or out loans.
            if param.pass != TyPass::Inout || pass != TyPass::In {
                return false;
            }
            mixed = true;
        }
        let path = declared_path(in proj, pi, k);
        // E0300: the projection is a field path of the parameter's type, or a
        // column of the tiled sequence it is.
        if path.is_empty()
            || (field_path(inout ck, param.ty, in path).is_none()
                && !column_path(in ck, param.ty, in path))
        {
            return false;
        }
        // E0301: no two projections overlap.
        for j in 0..k {
            let earlier = declared_path(in proj, pi, j);
            if overlaps(in path, in earlier) {
                return false;
            }
        }
    }
    true
}


fn add_row(inout p: Projections, inout ck: SoundCk, pass: u8, len: u64, x: u32, y: u32, known: bool, column: bool) {
    let at = p.syms.len();
    let fact_at = ck.symbols.len();
    if len > 0 { p.syms.push(x); ck.symbols.push(x); }
    if len > 1 { p.syms.push(y); ck.symbols.push(y); }
    p.paths.push(ProjPath { at, len, pass });
    if known { ck.facts.push(PathFact { ty: 10, at: fact_at, len, column }); }
}
pub fn admission_observe(i: u64) -> bool {
    let mut p = Projections { params: ChunkSeq::new[ProjParam](), paths: ChunkSeq::new[ProjPath](), syms: ChunkSeq::new[u32](), valid: true, mismatches: ChunkSeq::new[u32]() };
    let mut ck = SoundCk { params: ChunkSeq::new[ParamSig](), facts: ChunkSeq::new[PathFact](), symbols: ChunkSeq::new[u32]() };
    match i {
        0 => { // equal-same-pass
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
        },
        1 => { // equal-mixed-pass
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 0, 1, 1, 0, true, false);
        },
        2 => { // proper-prefix
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 2, 1, 2, true, false);
        },
        3 => { // reverse-prefix
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 2, 1, 2, true, false);
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
        },
        4 => { // suffix-disjoint
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 2, 1, 2, true, false);
            add_row(inout p, inout ck, 1, 2, 1, 3, true, false);
        },
        5 => { // different-first-symbol
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        6 => { // third-overlap-first
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 3 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
            add_row(inout p, inout ck, 1, 2, 1, 3, true, false);
        },
        7 => { // third-overlap-second
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 3 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        8 => { // three-separate
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 3 });
            add_row(inout p, inout ck, 1, 2, 1, 2, true, false);
            add_row(inout p, inout ck, 1, 2, 1, 3, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        9 => { // empty-first
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 0, 0, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        10 => { // empty-second
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 0, 0, 0, true, false);
        },
        11 => { // unknown-type
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, false, false);
        },
        12 => { // column-fact
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, true);
        },
        13 => { // wrong-mode
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 2, 1, 2, 0, true, false);
        },
        14 => { // ordinary-in-to-inout
            ck.params.push(ParamSig { pass: 0, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 0, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        15 => { // mixed-valid
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 2, 1, 2, true, false);
            add_row(inout p, inout ck, 0, 2, 1, 3, true, false);
        },
        16 => { // missing-span
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 99, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
        },
        17 => { // same-symbol-other-formal
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 1 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            ck.params.push(ParamSig { pass: 1, name: 2, ty: 10, projections: 0, start: 3, end: 4 });
            p.params.push(ProjParam { start: 3, end: 4, first: 1, count: 1 });
            return declaration_admission(inout ck, in p, 0) && declaration_admission(inout ck, in p, 1);
        },
        18 => { // zero-and-max-sibling
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 2, 0, 0, true, false);
            add_row(inout p, inout ck, 1, 2, 0, 4294967295, true, false);
        },
        19 => { // zero-symbol-prefix
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 0, 0, true, false);
            add_row(inout p, inout ck, 1, 2, 0, 4294967295, true, false);
        },
        20 => { // invalid-producer-outside-prefix
            ck.params.push(ParamSig { pass: 1, name: 1, ty: 10, projections: 0, start: 1, end: 2 });
            p.params.push(ProjParam { start: 1, end: 2, first: 0, count: 2 });
            add_row(inout p, inout ck, 1, 1, 1, 0, true, false);
            add_row(inout p, inout ck, 1, 1, 2, 0, true, false);
            p.valid = false;
        },
        _ => { return false; },
    }
    declaration_admission(inout ck, in p, 0)
}
fn sound_main() -> u64 {
    if admission_observe(0) != false { return 100; }
    if admission_observe(1) != false { return 101; }
    if admission_observe(2) != false { return 102; }
    if admission_observe(3) != false { return 103; }
    if admission_observe(4) != true { return 104; }
    if admission_observe(5) != true { return 105; }
    if admission_observe(6) != false { return 106; }
    if admission_observe(7) != false { return 107; }
    if admission_observe(8) != true { return 108; }
    if admission_observe(9) != false { return 109; }
    if admission_observe(10) != false { return 110; }
    if admission_observe(11) != false { return 111; }
    if admission_observe(12) != true { return 112; }
    if admission_observe(13) != false { return 113; }
    if admission_observe(14) != false { return 114; }
    if admission_observe(15) != true { return 115; }
    if admission_observe(16) != false { return 116; }
    if admission_observe(17) != true { return 117; }
    if admission_observe(18) != true { return 118; }
    if admission_observe(19) != false { return 119; }
    if admission_observe(20) != true { return 120; }
    42
}

```
