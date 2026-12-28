# @vesper/optimize

The AST optimizer proposes rewrites of pure integer
expressions by equality saturation on [`@vesper/egraph`](../vesper-egraph/README.md),
records a certificate for each rewrite, and checks every certificate before
it installs the replacement. It also specializes closed tail-arena requests.
The driver (`@vesper/driver-front`,
`optimize_checked`), `@vesper/stage2` and the CLI use it.

| File | Contents |
|---|---|
| `src/ast_pass.ves` | The module walk. Checked expression types and source capacities stay attached to their original spans and nodes |
| `src/search.ves` | The bounded proof producer: the source's shallow terms, the proof-carrying union forest (`Builder`), constant folding of the prefix, the budgeted saturation search, extraction, and the replay of recorded applications into proofs |
| `src/witness.ves` | The certificate checker: `bind_source`, `validate_terms`, `compare_input`, `compare_output`, `build_candidate`, `check_rule`, `verify` |
| `src/vrwc.ves` | Encodes the version 1 prefix terms for integer rules |
| `src/vrwc_v2.ves` | Encodes and reads back the proof tables and the handler and region records for the version 2 chain |
| `src/arena_witness.ves` | Checks the installed address and cursor against the original arena request |
| `src/budget.ves` | `Budget` (`work`, `metadata`, `names`, `reserve`) and a capacity counter beside each sequence |
| `src/input.ves` | `Tree` (an `@vesper/ast` `Ast` plus two capacity columns), `TypeRow`, `Cert` (`TermRow`, `ProofRow`) and their decoders |
| `src/arena_match.ves`, `src/arena_storage.ves`, `src/tail_arena.ves` | Arena request matching and the closed tail-arena byte allocator, selected only in the typed AST |
| `src/lib.ves` | The entries (`optimize_checked`, `optimize_checked_with_vrwc`, `optimize_checked_with_vrwc_v2`, `optimize_module_bytes`, `optimize_propose`, `optimize_verify`, `optimize_decode`, `optimize_sizes`) |

## Replaying a build

For a single Vesper source file, set `VESPER_WASM_REWRITE_CERT=1` on
`vesper build --target wasm32-wasip2`. A successful build writes the
version 2 chain to the output path with `.vrwc` appended. A package build,
an unoptimized build or a program without an installed rewrite cannot
satisfy the request. The CLI writes the component first. If it cannot
write the certificate, it reports failure and the component can remain
on disk. Use a fresh output directory and check the exit status before
using either file.

The optimizer produces two views of a single pass. `optimize_checked_with_vrwc`
returns the version 1 chain for representable integer rules.
`optimize_checked_with_vrwc_v2` returns the site records used by the CLI.
The standalone checker replays the complete version 2 chain before the CLI
can write it.

The optimizer encodes each arithmetic step, decodes it and passes the
decoded proof to `witness::verify` against the original and candidate nodes.
Only an installed step enters the chain. Each specialized allocator adds
two records at the same site, one for the tail resumption and one for
the region charge. A certificate on its own has no source identity.
The [independent replay test](../../tools/ddc-path-b/README.md#reading-the-test-evidence)
compares the exact sites, rules and operands, checks the program results
and exercises the overflow and exhaustion cases.

## Budgets

The certificate checker is a resource-bounded gate. Every check, limit and
charge runs in a fixed order, and a result reports the error position and all
three spent counters. `metadata` is charged for every vector growth by the
capacity a growth would request (`max(required, 2 * capacity, 1)`), so
`budget::reserve` takes the length of the sequence and a `cap` counter that
models the capacity. Element sizes are the `S_*` constants in `witness.ves`,
their values on 64-bit targets.

The input carries what an AST does not keep: the capacities of the
candidate's strings and vectors and of the certificate's two vectors.
