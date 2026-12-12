# Production proof coverage

Run `aspect ci measure-verifier-coverage` with Lean 4.35.0 and the pinned Wasmtime. The task builds the Stage 2 inventory, the packaged CLI and the source receipt exporter. To use local builds, pass `-- STAGE2_COMPILER PACKAGED_CLI`. The JSON records a Git blob ID for each input artifact and each measured source file.

## Measured results

The [third measurement](native-verifier-coverage-v3.json) verifies **38 of 45 annotated functions (84.4%)**, or **38 of all 760 sampled functions (5.0%)**. The task looks up the same path and function pairs from both historical snapshots and rejects lost members or a reduction in their clause counts.

| Cohort | Verified / annotated | Postconditions in verified functions / written | Validity queries | Model witnesses |
| --- | ---: | ---: | ---: | ---: |
| [Original annotations](native-verifier-coverage-v1.json) | 29 / 36 | 38 / 60 | 88 | 33 |
| [Second measurement](native-verifier-coverage-v2.json) | 36 / 43 | 46 / 68 | 573 | 40 |
| [Third measurement](native-verifier-coverage-v3.json) | 38 / 45 | 48 / 70 | 955 | 42 |

The two new lexer checks cover `is_ident` and `is_hex`. Their postconditions specify byte ranges, including underscore. The verifier substitutes a single same-width word argument into an unannotated Boolean helper and checks its body against the caller's column. A helper can use literal constants. The checker rejects ambiguous names, free variables, nested predicate calls, recursion and arithmetic outside this fragment. Each classifier produced 191 integer refutations and one integer model. Independent Lean replay accepted all 384 records. Changing either result to constant false produced E0701.

| Population | Functions | With postconditions | Verified | Postconditions in verified functions / written | Validity queries | Model witnesses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Standard library | 125 | 18 | 13 | 21 / 36 | 22 | 17 |
| Compiler | 379 | 15 | 13 | 13 / 20 | 914 | 13 |
| CLIF | 101 | 3 | 3 | 3 / 3 | 3 | 3 |
| Certificate package | 155 | 9 | 9 | 11 / 11 | 16 | 9 |
| **All** | **760** | **45** | **38** | **48 / 70** | **955** | **42** |

Excluding the certificate package gives 29 of 36 annotated functions across 605 declarations, 37 of 59 postconditions, 939 validity queries and 33 model witnesses. This population differs from the original 36 annotations. Across all 760 declarations, 715 have no written postcondition. Seven annotated declarations with 22 postconditions have no complete manifest. The snapshot leaves `intended_vcs` null. The missing dependency is a compiler pass that enumerates all evaluation paths, callee requirements, heap transitions and loop preservation and descent obligations even when the first unsupported operation prevents lowering. The 955 checked validity queries alone cannot establish the greater-than-90% VC target.

The original 18 functions still give 11 verified and seven invalid. The verifier cannot certify FlatTable insertion and removal, BTree insertion, `stable_sort`, `sort`, `parse_build` or `c_check`. The [seven remaining correspondence proofs](native-verifier-corpus.md#the-seven-remaining-public-functions) describe the missing transition for each body. For `lex_step` and `c_find`, the goals cover each evaluation edge. The match between the source and those edges is still checked syntactically.

The task reports `intended_vcs` for a nonempty group of written contracts only if every annotated declaration supplied a complete, independently replayed manifest. The 742 declarations outside the original 18 include 27 annotated functions. Those 27 account for 944 validity checks and 31 model witnesses. The other 715 have no written postcondition. The 944 checks exclude all seven lowering failures, so they cannot serve as the denominator for production coverage.

The new lexer contracts cover whitespace, trivia, option operators and indentation. Each rejects a constant false result. CLIF's `inc` rejects returning the unchanged argument and `set_u32` rejects an omitted store. The standard library's `saturating_add_u64` specifies both overflow and ordinary addition. Replacing saturation with unconditional wrapping addition produces a counterexample.

## Sampling frame

The original 18 functions remain a fixed cohort. The expansion includes private functions, public functions and methods in every source module named by the v7 corpus or its supporting set. It also includes the compiler's `check_blocks.ves`, which implements lexical scopes and ownership environments, and the top-level public functions throughout `vesper-cert/src`. Each declaration appears once. This selection includes functions with no written contract and the zero-argument functions the compiler uses as named constants. The two v7 supporting functions belong to the expansion. [v7 corpus](native-verifier-corpus-v7.json)

The task enumerates formatted function headers outside top-level test blocks. For every selected header, it checks the name and starting byte against the Vesper lexer's declaration range. It lifts the production postconditions and submits the executable body to ordinary `vesper verify --json`. A certified CLIF `set_u64` must return a postcondition counterexample when its store is removed.

This sample adds contracts for all three graph default-read helpers (`get32`, `get64`, `get_bool`) and the lexer's three primitive identifier classifiers (`is_digit`, `is_upper`, `is_lower_start`). Each read specifies both the in-bounds value and the out-of-bounds fallback. The classifiers specify the digit, uppercase, and lowercase-or-underscore character sets. Their verification units include the production byte-boundary helpers. Each newly certified read or classifier must also reject a constant-return replacement with a postcondition counterexample.

## Reading the measures

- **Function coverage** divides verified functions by every function selected, including functions missing a postcondition. Contract acceptance among annotated functions uses the smaller `with_postcondition` denominator.
- **Postcondition coverage** divides the number of written `ensures` and `try_ensures` clauses in verified functions by all such clauses. A clause can generate several obligations. A function that stops during lowering or proof search receives no credit for individually unchecked clauses.
- **Receipt queries** count the records in a regenerated complete manifest for each accepted function. The task independently replays each stream against that manifest in Lean. Kinds reported separately include satisfiable-model checks and refutations. A failed lowering can prevent the remaining obligations from being generated. Until the compiler enumerates those obligations even on failure, the total number of intended VCs and the percentage solved across the whole sample are unknown.

The phase 3 target concerns VCs from the standard library and compiler passes. Certificate-package rows are a separate comparison cohort. The JSON preserves paths, individual verdicts and query kinds so those populations can be reported separately. [Receipt acceptance](certificate-replay.md)

A separate measurement enumerates 306 generated verification conditions from 33 scanner and recovery functions. Lean checked all 306. The packaged verifier certified 261 as `verified` and returned `vacuous` for 45 whose hypotheses contradict each other. The scanner measurement gives a VC denominator for this part of the compiler. [Results and reproduction](native-scanner-vcs.md)
