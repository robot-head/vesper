# Native verifier corpus

All 18 selected functions have written contracts in v2. The native checker verifies nine of them, up from five in the original baseline. The four new proofs cover the length and contents of both ChunkSeq fill helpers, the value of the FlatTable hash mixer on zero, and the BTree slice fallback on an out-of-bounds read. [v1 baseline](native-verifier-corpus-v1.json) · [v2 results](native-verifier-corpus-v2.json)

Run `aspect ci inventory-native-contracts -- --corpus-only` to reproduce the measurement. Add `--require-complete` to require a verified proof for every member. The JSON records each declaration and clause as a half-open byte range in a named source blob.

For annotated members, the runner parses and formats the original module. It checks the selected declaration with its source-adjacent clauses, erases a successful proof, and compares the formatted executable module with the original. A verdict of `invalid` means the verifier did not accept the input. Ghost erasure requires an accepted proof.

In v3, the native checker verifies the original lexer progress clause. The lexer tests the candidate cursor before returning it, and a stalled active cursor raises a diagnostic. The executable comparison against the original lexer covers ordinary tokens, trivia and repeated EOF. [Lexer argument](native-verifier-lexer-progress.md) · [v3 results](native-verifier-corpus-v3.json)

Six contracts admit concrete counterexamples. Each inventory run compiles the witnesses against the package sources and checks their exported return values. The JSON preserves the native checker verdict and records each reproduced witness separately. The strict gate still requires a proof for every member.

| Contract | Execution that violates a written clause |
| --- | --- |
| FlatTable `insert` | A caller inserts key 1 and clears the public `vals` sequence. Inserting key 1 again leaves it without the supplied value. |
| FlatTable `remove` | A caller inserts two bindings, appends an extra value to `vals`, and removes the first key. The surviving key's value changes from 20 to 99. |
| BTree `insert` | A valid singleton receives a second distinct key. Under a compiler-accepted `Ord` model that compares distinct keys as `Greater` in both directions, the resulting traversal violates sortedness. |
| `sort`, `stable_sort` | The same comparator makes every permutation of two distinct keys violate the pairwise sortedness clause. |
| Parser `parse_build` | A legal `SyntaxMemory` handler discards writes and returns EOF for the first token. On empty source the parser returns a successful digest while the reported token count is zero. |

The FlatTable contracts need a representation invariant, the ordering contracts need laws for `Ord`, and the parser's storage guarantee needs a read-after-write law or a proof scoped to its concrete handler.

For `c_check`, the Lean model establishes that a completed declaration traversal visits every eligible declaration and rejects duplicate names within each namespace. It also establishes the byte comparator's lexicographic order. Applying these results to the package requires connecting the decoded declaration list and validator call trace to the source execution. [Declaration traversal proof](../../lean/CompilerDeclarationTraversal.lean)
