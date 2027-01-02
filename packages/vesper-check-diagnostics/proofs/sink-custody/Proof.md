# Selected linear Sink ownership and occurrence identity

The symbolic contract checker source_proof.apply_function evaluates
Sink arguments and settles their values, records the old snapshot,
and sets its admission gate only for Inout. Its separate moved-bit
array marks Inout and Out, not Sink. Sink is not a writable loan
entry and that
symbolic snapshot does not remove the caller's frame. Static ownership
consumption belongs to the separate real linear.ves diagnostic walk:
call resolves the effective pass, walk receives ownership for Sink,
and a direct name reaches use_name. This distinction prevents
conflating a non-writing symbolic loan with a non-copy owned move.

This projection retains original whole-name consumption and reverse
lexical lookup bodies. It uses original Bound, FailUnwind, Ex, ParamSig,
TyMode, Ck.ex and Ck.param declarations, explicit selected Proof/Ck
fields and finite read-only query adapters. The mode, drop and
earlier-in-call queries do not establish their full original metadata/
loan resolution; supplied negative earlier-in-call is an explicit
input admission premise. The selected_name_argument wrapper is the
selected direct known-callee, name-expression path, not full original
call or walk extraction. It retains actual explicit-pass precedence
and resolved formal pass otherwise and the owning Sink condition.
Unsupported expressions/passes fail closed in the wrapper. The
whole-name proofs cover already known modes and empty handler frames;
other source metadata branches are not claimed verified.

SinkProof derives the original finite owning known linear Bound
transition: the actual selected occurrence's consumed flag becomes
true and the original moved start/end span is written. The actual
set_bound is an in-bounds array update rather than deletion of a
symbolic frame or mutation of other occurrences.

SinkFind derives actual finite reverse lexical lookup from a present
known name and absence of a later binding with that name. No selected
lookup result is assumed in the composed theorem. Actual occurrence
update preserves length, unrelated rows, diagnostic array and ok flag.
SinkRefusal proves the selected direct argument route at exact residual
fuel, analogous actual known affine drop-handle move, prior-loan
refusal, nonowning live borrow, already-consumed linear use diagnostic
and borrowed linear move diagnostic. E0303 reports the original move
span and does not consume a second time. E0305 deliberately marks
diagnostic consumed state and the multi-cause move sentinel while
emitting a refusal finding; a true internal ok flag on that branch is
not evidence of source acceptance or custody transfer.

SinkJoin composes actual latest lexical lookup with the selected
owning route, and derives next same-occurrence second-use diagnostic
from the original moved span and stable lexical names. These are static
checker custody/diagnostic properties, not an operational model of
linear physical values or ordinal graph transfer. No claims of
general partial moves, closures, handlers, branches, ownership through
mutable views, complete type metadata/loan scans, full original linear
walk, or source-to-runtime criterion closure are made.

## Source locks

| Path | Blob |
|---|---|
| packages/vesper-check-diagnostics/src/linear.ves | 2ba9b1f9144c597a3232af0b1a8a93d1dd8165be |
| packages/vesper-check-core-typing/src/exprs.ves | ae651ed0c943c0df1a62c7f4921ad948fa3f4cea |
| packages/vesper-check-data/src/types.ves | ead5f7730a8f10f36ceed512df24409f2f62210c |
| packages/vesper-check-data/src/drain.ves | e074062fb49fe9a4553cd19806911335c0297614 |
| packages/vesper-check-data/src/util.ves | f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25 |
| packages/vesper-check-diagnostics/src/source_proof.ves | 50c405dba5d549578633d4dd3bfd522c913bd22a |

The exact retained original declarations have these SHA-256 locks,
including original leading line indentation, each complete declaration
through its closing brace, and one final LF. Projection field
definitions and explicitly labeled query adapters are not claimed
to be literal complete Ck/Proof or metadata bodies.

| Source file | Declaration | SHA-256 |
|---|---|---|
| linear.ves | `fn bound_at(` | 62a5c12570ecdc7982337921d2bc571fcfe84c6f7d184e6fa6346baa04ae109d |
| linear.ves | `fn set_bound(` | d487fccfe425aacbf9190bff42aefd767918c17d90e98bc4df02260472c7b14e |
| linear.ves | `fn find(` | 20850a4e08a77d54f2bbbfdee9b94c8def336de08e9d9b6595f3d6817d1bf8f0 |
| linear.ves | `fn owes(` | 1317a3ac68daf811a9a77d2822812e4e2faa8bce73ba2821af02230e12cbd13c |
| linear.ves | `fn lin_of(` | d9ba9c6b2337ae80406a902ddb425197b2322151ea64c06d774b19ebea7d710a |
| linear.ves | `fn ex_type(` | 2940acf2af21859059e0aa4673eb1fde1848aae5fc3577cfd2171a4447d61c93 |
| linear.ves | `fn mode_at(` | 7f24a4be4c95498dc1b5ed94e6ad887768e83e085885088fa3bd2e8f3fae1876 |
| linear.ves | `fn note_move(` | 53ea2e8ffae24194e9456e654a2f8ffd0b8c983ec2ef0c1e95ab78d2f0154a86 |
| linear.ves | `fn use_name(` | 61ecb5df8cd1ebcf1d12684df27c2ee5afc851abc75dc12e690a6b3313111bd6 |
| linear.ves | `fn borrowed_parameter(` | 5e439c0fe4a09b764896b29e04a3b78627c2230eba5d600b7a3e6c0d0d703526 |
| linear.ves | `struct Bound` | a98655b8e40dbaf7598fe7b1e09236fc40c286ca2159c18f3e0f0bf41f27aab1 |
| linear.ves | `struct FailUnwind` | a68e484bf28e959b44de3b707358b1111cb9cef618d01eaf5cb3b0be73be80d5 |
| exprs.ves | `struct Ex` | 47cf4b7fbf03c743e9285eda38a9a43823deb674b25c92208f5c02b085bef370 |
| exprs.ves | `struct ParamSig` | f1e471dd41e64cdaedf0f4eb33e00a7613b01d64c4abb7549f0f06265a09f71c |
| exprs.ves | `fn ex(in self` | fcda1fdbec309574ed32de04673dbdfd276ad778d5338cb787dc4bb7550b6b34 |
| exprs.ves | `fn param(in self` | dd67caa851f979836330351e69114ac9db845e51f2168b471b81890e60dcd409 |
| types.ves | `enum TyMode` | afea6f55e25f601cf892832fc5eee823f747db189dbc283f1bae96ea127796ea |
| util.ves | `fn u32_at(` | fdc6c7638b828ea89c42970413a82515da3e1e00f515cb86127e88d1e7eb2364 |
| util.ves | `fn u64_at(` | d7f34a340be7cfec268d89fa112ee76e6aaf2fdb8fc8a5836326684c568d296a |

## Replay

Use [Replay.md](Replay.md), copying code blocks as documented.
Use pinned official Vesper bootstrap-4 executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
and Lean 4.37.1.

| File | SHA-256 |
|---|---|
| Sink.ves | 0643ca5ca29fff077928279e95265feb757646efa319847add1b5e066264932c |
| SinkNative.ves | 5357c768a6d5dfe21cc1ef51f7b389d2e36b331741caa27104c41cefba017a89 |
| PublicSink.ves | debe564530e9ecf9a93e2277d3fdc73324ecd2dbf72167d695c5b2335a7d8b23 |
| PublicMoved.ves | 5a958b65bb5b7539560a03b51189c125891d043195bcff141530c9b73ad1d51e |
| PublicBorrowed.ves | b265960832d873b632a898b32427f644184e63f76a13f4468caa102abefb3b50 |

Run `vesper check Sink.ves --json`, expected empty diagnostics, and
`vesper emit Sink.ves --emit lean` to generate Sink.lean.
The normal emission has 532 lines and 267909 UTF-8 bytes, SHA-256
`1ca28c2f41e8f6b1959b41a85add51473ca609e3cce2bd863e09c99f3b2e7d22`.
No generated source body is edited; the exact normal emitted module
is the dependency of the checked-in proof modules.

Copy the four proof modules into the scratch directory and compile
in this order, with scratch on LEAN_PATH, using
Lean `--trust=0 -DmaxRecDepth=32000`, writing each module's olean.

- `Sink.lean` (normal emission)
- `SinkProof.lean`
- `SinkFind.lean`
- `SinkRefusal.lean`
- `SinkJoin.lean`

The seventeen named axiom reports expose the kernel dependencies
of the original source-linked transition and occurrence proofs.

Check SinkNative.ves with empty diagnostics, build it directly and execute
the native program. Eight control groups cover linear/affine moves by
explicit and resolved formal pass, second use, explicit borrow overriding
formal Sink, prior-loan refusal, borrowed linear refusal and unowned
nonparameter refusal. The positive public Sink source must check
with empty diagnostics, evaluate to 42 and exit 42 natively.
The actual public moved source must report E0303 at 205..206, with
original binder 124..125 and earlier owning use 170..171.
The borrowed source reports E0305 at 142..143 with borrowed
parameter 108..119. These public observations are not captured
internal checker rows; native finite projection controls and public
source checks are separate evidence.

This directory is standalone and does not alter the manuscript
acceptance gate.
