# Checked initializer and frame replay — Chapter 1 item 7

The finite certificate in `PublicInitializerReplay.lean` accepts a bounded raw
initializer graph with typed integer constants and recursively binary ordinary
records. It checks a unique SSA row, nominal type tag, constructor name, field
names and cardinality, then recursively reconstructs model values in declared
field order. A root Bind names the observed SSA value. From successful
reconstruction the kernel derives the list of full capability trees, `VSL`,
the model's owned `Pcg.read` at any valid projected type path and the
associated runtime `VT`.

The raw observation is normalized from the pinned executable's checked-source
Place IR and declared nominal field layout. This is not a theorem about
arbitrary source parsing, type elaboration, backend representation, or
proof-producing source execution. The external observation must faithfully
retain SSA IDs, definition-before-use order, typed nominal constructor/field
rows, and distinct lexical Bind slots, and determine source mutability and
parameter modes. The nominal schema inputs restrict the model to two fields,
no field-modality overrides, non-generic copy records, and u64 leaves.
The one-field source `Ticket` is abstracted to one model handle with the
identity of its unique constructor SSA occurrence. The model discards that
wrapper's scalar payload after checking its type. This is not a physical
address or an assertion that arbitrary source resources have unique
representation, or that arbitrary supplied Bind lists satisfy linear
custody.

For the concrete checked anchor, the replay constructs the initialized
main frame rather than assuming it is full, and identifies the call-only
continuation after initialization. The model program contains the observed
callee signatures, one field assignment, the two relay calls and one
abstract Ticket consumption. The source's final conditional is an evaluator
oracle, not represented as a model continuation. The kernel derives concrete
`SinksOK`, `BorsOK`, `AllCompat`, `TyS.call`, `FrameOK`, `ProgOK`,
`StackOK`, and instantiates the real model `call_ok` at both calls.

## Replay inputs

The exact model is `lean/MetatheoryPlaces.lean` at blob
`3aeca58034d2f29c7e86c72228349c92200400f8`. Use the official pinned
bootstrap-vesper-4 executable (stage3-ddc, SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`) and
Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).

The pinned executable's source is `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`.
The model and independent main source locks use
`3992a8b5a015c95759ac22b2f95da9dfec8a0957`.

| Source | Pinned source blob | Model-main source blob |
| --- | --- | --- |
| `packages/vesper-check-lower-input/src/chroma.ves` | `5391f92fb7ce2b639bd3e10a9ce5cf834fc1c00b` | `d37b908b2cfdd024adeca8f6ca22ec36d4d913bd` |
| `packages/vesper-check-lower-input/src/lint_input.ves` | `1a61ea7539d7f9ddf2915c53a37f4a27b8a4f08c` | `e712292b30c2b66ef41be8de7a6e8323d0db14ce` |
| `packages/vesper-cli/src/tool_facts_lint.ves` | `8efeb4d6ef7154c7bfbdedffb9e3d015a48b213c` | `3ddf56b7a4d32c22c0254836348efe50fb31c3a6` |
| `packages/vesper-place-ir/src/json.ves` | `1dfcfb20a3500b0e95be3c4b6ed22803b56642f2` | `afa8d7cb1c2a421b7a687b6906885c4e5b4402f3` |
| `packages/vesper-check-data/src/world.ves` | `a9fa6c2a5027922845d26ce6a9d63a9390c433a6` | `f04234f694b98bc8ca1e4c24e9cbbd428d616c42` |
| `packages/vesper-check-core-typing/src/exprs.ves` | `b0ed5541191233c8c7b502464680e708c47f7c6b` | `500472e2f206bc023474cddb6279a924225f51a8` |
| `packages/vesper-check-diagnostics/src/linear.ves` | `8d85a08c7657ad70cb125a685a83f24ad3b50327` | `80099e3a17f8ee98d7661200826ac620c82217b7` |

The public Chroma binding hovers come from the checker's `mode_of` and
typed span lookup; `lint_input.ves::put_struct_fields` reads actual
non-enum World variant field rows. The public lint functions expose formal
passing modes and typed access actions; `moves_noncopy` distinguishes
the Ticket sink from the scalar copy read. Chroma's linear lexical
occurrences alone are not a complete ownership proof. These are checked
public observations, not a direct export of all internal Ck/Bound tables.

The core typing tables include expressions, Bind rows (name, type, pass,
mutable, site), FnSig and ParamSig. World ADT rows refer to variant and
field rows (name, type, modality), and `field_step` resolves a field from
the parent type. The linear checker has a separate binding usage/consumption
walk. The symbolic source-proof Local rows only carry name and value; a
symbolic product alone does not establish the source ownership state.
The certificate deliberately uses typed raw IR, not that symbolic product
as a substitute for actual source initialization evidence.

## Exact source fixture

Save this source as `fixture.ves`, retaining the final LF.

```vesper
copy struct Pair { a: u64, b: u64 }
copy struct Root { left: Pair, right: Pair }
linear struct Ticket { value: u64 }

fn pair_schema(in p: Pair) -> u64 { p.a }

fn consume_ticket(sink ticket: Ticket) {
    let Ticket { value: _ } = ticket;
}

fn copy_between(inout left: u64, inout right: u64) {
    left = right;
}

fn relay(inout placed: Root, sink ticket: Ticket) {
    copy_between(inout placed.left.a, inout placed.right.b);
    consume_ticket(sink ticket);
}

fn main() -> u64 {
    let mut root = Root { right: Pair { b: 42, a: 21 }, left: Pair { b: 7, a: 11 } };
    let ticket = Ticket { value: 99 };
    relay(inout root, sink ticket);
    if root.left.a == 42 && root.left.b == 7 && root.right.a == 21 && root.right.b == 42 {
        42
    } else {
        0
    }
}
```

```sh
"$VESPER" check fixture.ves --json
"$VESPER" run fixture.ves
"$VESPER" emit fixture.ves --emit ir --no-opt > raw.json
"$VESPER" tool-facts chroma --source fixture.ves --out chroma.json
printf '%s\n' "$PWD/fixture.ves" > sources.txt
"$VESPER" tool-facts lint --source sources.txt --out lint.json
```

The expected check JSON is `[]`; the evaluator oracle is 42. Use the
unoptimized IR, not an optimized equivalent, because the witness concerns
the actual nominal initializer and Bind rows. In `functions.main` the
call's first block contains only Constant, Data, Bind and Read instructions
before the first relay call. Match each initializer instruction's `dest`
against the function `values` type map; all its referenced child IDs occur
earlier. Compare the raw field labels and their exact child IDs, not their
source or declaration order inferred from a value's equality.

| SSA dest | Type | Operation | Source span |
| --- | --- | --- | --- |
| 0 | u64 | Constant 42 | 528..530 |
| 1 | u64 | Constant 21 | 535..537 |
| 2 | Pair | Data Pair [b:0, a:1] | 518..539 |
| 3 | u64 | Constant 7 | 557..558 |
| 4 | u64 | Constant 11 | 563..565 |
| 5 | Pair | Data Pair [b:3, a:4] | 547..567 |
| 6 | Root | Data Root [right:2, left:5] | 504..569 |
| 9 | u64 | Constant 99 | 604..606 |
| 10 | Ticket | Data Ticket [value:9] | 588..608 |

Bind source name `root` at 497..501 is `$slot7_root`, value 6, with
`locals[$slot7_root] = Root`. Bind `ticket` at 579..585 is
`$slot11_ticket`, value 10, with `locals[$slot11_ticket] = Ticket`.
Both Bind patterns have the exact source identifier span, the Data type
agrees with the local type, and they have distinct slot names. The only
Ticket Data constructor in the prefix is SSA 10. Chroma hovers at those
spans read `root : Root (mod copy)` and `ticket : Ticket (mod linear)`.
The Pair parameter hover is `in p: Pair (mod copy)`; the relay parameter
hovers read `inout placed: Root (mod copy)` and
`sink ticket: Ticket (mod linear)`. The two scalar parameters are
`inout ...: u64 (mod copy)`.

The matching lint facts' `parameters[].struct_fields` are `[a,b]`
for `pair_schema.p`, `[left,right]` for `relay.placed`, and
`[value]` for the Ticket parameters. Verify the declaration type and
pass in `parameters[].parameter` match the raw function `params`
row. Scalar parameters have no struct fields.

| Call | Call span | Argument SSA | Pass | Root and path |
| --- | --- | --- | --- | --- |
| main → relay | 614..644 | 13 | Inout | $slot7_root, [] |
| main → relay | 614..644 | 14 | Sink | $slot11_ticket, [] |
| relay → copy_between | 373..428 | 0 | Inout | placed, [left,a] |
| relay → copy_between | 373..428 | 1 | Inout | placed, [right,b] |
| relay → consume_ticket | 434..461 | 3 | Sink | ticket, [] |

Each argument `value` must be the unique actual earlier Read
instruction's `dest`, with matching root, path, pass and type. The
outer Read source spans are exact root/ticket names; the relay's
Reads are 392..405, 413..427 and 454..460. In the relay function the
raw parameter types/passes are Root/Inout and Ticket/Sink. In
`copy_between` both parameters are u64/Inout, and the raw right
Read (dest 0, pass Sink, source span 307..312) feeds the sole Write
left=0 at 300..312; the lint action says moves_noncopy=false for
the read. In consume_ticket the Ticket/Sink parameter feeds a raw
Sink Read dest 0, then its constructor destructuring Bind (wildcard
scalar member) at 232..238. The lint facts identify the non-copy moves
on both Ticket sink uses; no hidden heap pointer is inferred.

The certificate's raw row IDs and Bind SSA IDs above appear verbatim
in the Lean module. It also checks mutations of these rows and
reconstructs the same values after swapping initializer field order.
Run the kernel from the repository root:

```sh
mkdir -p /tmp/public-init-lean
lean --trust=0 -o /tmp/public-init-lean/MetatheoryPlaces.olean lean/MetatheoryPlaces.lean
LEAN_PATH=/tmp/public-init-lean lean --trust=0 packages/vesper-check-diagnostics/proofs/PublicInitializerReplay.lean
```

The theorem audit at the end of the proof uses only standard Lean axioms.
The fixture's full mutable parameter and intentionally writable scalar
reborrow exercise the whole-place/reborrow route rather than the more
restrictive projected-parameter idiom.
