# Recovered declaration and macro delimiter boundary

Chapter 1 item 21 (#7802). This standalone source-linked proof concerns the actual recovery declaration-prefix and extent scanners, macro delimiter/work/depth loop and recovery row publication. It is not a theorem of arbitrary lexical tokenization, parser/CST recovery equivalence, source grammar acceptance, or the complete recovery driver.

## Source closure and premises

The exact production definitions in the fixture are from:

- `packages/vesper-front/src/kinds.ves` (`af3fd11a21c6b0621f292b01845a15f4348b9749`)
- `packages/vesper-front/src/lex.ves` (`465482329c11d69d494c3f62f89a0f0c70aaf7f2`)
- `packages/vesper-front/src/lib.ves` (`8314efd3d157d340fb98dd8ce73c26b3b1d10645`)
- `packages/vesper-front/src/recover.ves` (`b3e2dd59575e053d42ed15f4d449fa30080dc262`)
- `packages/vesper-front/src/util.ves` (`aea1bdf8724122bbee9e2d448034ede8beda3fc1`)
- `packages/vesper-front/src/words.ves` (`cbe1ade8210af3f08f3767fcd58e42d4eb274c89`)

The fixture supplies the original `Tokens` parallel kind/start/context-word table, constructing rows from explicit token spellings and starts. It does not reimplement or certify the lexer. Natural offset interpretation requires aligned rows with a final EOF, monotone source spans and nonwrapping index/byte arithmetic, valid token kinds/context-word identifiers, and work/depth/site bounds within accepted limits. Some raw controls intentionally violate admission assumptions (zero depth, raw non-opener, oversized EOF offset, reversed range); these illustrate actual representations rather than broaden the accepted grammar.

`RecoveryProof.lean` establishes actual source equations for masked defaults, packed limit rows and full preflight error priority, work charge, token lookup/defaults, extent optional body endpoints, atomic five-word site writeback, and normal emitted macro delimiter transitions. The macro certificate describes each finite supplied row transition, including work balance, opening-depth gate, exact pushed expected closer, nonempty-stack pop (even on mismatched close), matching final close offset, and limit/work/depth refusal. Its induction yields the actual emitted `macro_end` return and writeback under the explicit finite execution certificate, using exact per-block fuel. It does not prove that arbitrary lexer output provides that certificate, the entire `extent` loop terminates, or that a guessed recovered extent is a valid parse. Entire `prefix`, `anchor`, macro recognition, `extent`, range selection and site-table observations are finite direct kernel controls in `RecoveryDirectProof.lean`. A raw macro scan seeds one initial expectation even for zero depth; the work or depth guard is applied at the actual subsequent source position, not assumed before that initial seed. Raw missing kind defaults to EOF, missing final token end defaults to its own start, and mismatched closers intentionally pop a nonempty expectation before returning no match.

## Replay

Save the full Vesper fixture below as `Main.ves` in a scratch directory. Use the official bootstrap-vesper-4 CLI pinned to source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Expected: `vesper check Main.ves --json` has no diagnostics, `vesper run Main.ves`, `vesper jit Main.ves`, and `vesper build Main.ves -o main.bin` followed by execution produce 42. A different return value identifies the observation that failed.

For compact kernel replay copy everything before the first `// case 0:` comment, plus the complete `case_0` function, and append `fn main()->u64 { if case_0(){42}else{100} }` in scratch `Compact.ves`. All production and observation function definitions in its normal Lean emission must match the corresponding definitions in the full fixture; only the case selection/entry differs. Use:

```
vesper emit Compact.ves --emit lean -o RecoveryExtract.lean
lean -o RecoveryExtract.olean RecoveryExtract.lean
lean RecoveryProof.lean
lean RecoveryDirectProof.lean
```

Use the scratch directory on Lean's module search path. Both proof files must kernel-check with only standard Lean logical axioms. The named replay fuel is for finite concrete checks, not a parser's user-facing work quota or an arbitrary termination bound.

For mutation replay replace one exact production hunk in a scratch copy of the fixture and keep the associated case as the entry, returning 42 on success and 100 on failure. Compare the complete changed observation to the original expected state. For kernel controls emit each actual mutant independently and check the changed full observation equality, then prove the negation of the original equality by rewriting with the changed equality and checking the resulting inequality. This avoids expanding a large false theorem for its diagnostic.

- `next_trivia_kept`, case 0:
  - Before: `j >= last(in t) || !trivia_kind(kind_at(in t, j))`
  - After: `j >= last(in t) || trivia_kind(kind_at(in t, j))`
- `context_word_unshifted`, case 11:
  - Before: `(w32(in t.sym, i) >> 24) == widen_u64(w)`
  - After: `w32(in t.sym, i) == widen_u64(w)`
- `mode_linear_missing`, case 5:
  - Before: `k == k_copy() || k == k_affine() || k == k_linear()`
  - After: `k == k_copy() || k == k_affine()`
- `tiled_skip_close_trivia`, case 17:
  - Before: `next(in t, inc(i)) }  fn prefix`
  - After: `inc(i) }  fn prefix`
- `tiled_truncated_accept`, case 18:
  - Before: `if kind_at(in t, i) != k_r_paren() {         return at;     }`
  - After: `if kind_at(in t, i) != k_r_paren() {         return i;     }`
- `fip_nonfn_admitted`, case 15:
  - Before: `if saw_fip && k != k_fn() {`
  - After: `if false {`
- `public_mode_fn_admitted`, case 6:
  - Before: `if !is_type(kind_at(in t, i)) {`
  - After: `if false {`
- `effect_alias_ignored`, case 7:
  - Before: `if k == k_effect() && word(in t, after, w_alias()) {`
  - After: `if false {`
- `self_name_refused`, case 2:
  - Before: `|| (kind == DECL_FUNCTION && nk == k_self_kw())`
  - After: `|| false`
- `function_name_wrong_kind`, case 0:
  - Before: `(DECL_FUNCTION, k_lower())`
  - After: `(DECL_FUNCTION, k_upper())`
- `impl_anchor_missing`, case 8:
  - Before: `if head.kind == DECL_IMPL {                 true`
  - After: `if head.kind == DECL_IMPL {                 false`
- `use_anchor_broadened`, case 12:
  - Before: `word(in t, next(in t, inc(at)), w_model())             } else {`
  - After: `true             } else {`
- `missing_name_anchor`, case 1:
  - Before: `head.name != Option::None`
  - After: `true`
- `macro_upper_refused`, case 21:
  - Before: `if k != k_lower() && k != k_upper() {`
  - After: `if k != k_lower() {`
- `macro_bang_ignored`, case 20:
  - Before: `if kind_at(in t, n) == k_bang() {`
  - After: `if false {`
- `quote_spelling_unchecked`, case 26:
  - Before: `spelled(in b, in t, at, in "quote".as_bytes())`
  - After: `true`
- `quasiquote_unrecognized`, case 24:
  - Before: `spelled(in b, in t, at, in "quasiquote".as_bytes())`
  - After: `false`
- `syntax_quote_unrecognized`, case 25:
  - Before: `spelled(in b, in t, at, in "syntax_quote".as_bytes())`
  - After: `false`
- `closing_bracket_wrong`, case 30:
  - Before: `} else if k == k_l_bracket() {         k_r_bracket()`
  - After: `} else if k == k_l_bracket() {         k_r_paren()`
- `macro_stack_not_reset`, case 29:
  - Before: `stack.clear();     stack.push(closing(kind_at(in t, open)));`
  - After: `stack.push(closing(kind_at(in t, open)));`
- `macro_bound_inclusive`, case 34:
  - Before: `if i >= limit {             break;`
  - After: `if i > limit {             break;`
- `macro_depth_strict`, case 38:
  - Before: `if stack.len() >= l_depth(in lim) {                 return (13, Option::None);`
  - After: `if stack.len() > l_depth(in lim) {                 return (13, Option::None);`
- `macro_work_ignored`, case 36:
  - Before: `if !charge(inout work, 1) {             return (17, Option::None);`
  - After: `if false {             return (17, Option::None);`
- `macro_mismatch_ignored`, case 31:
  - Before: `if top != k {                 return (0, Option::None);`
  - After: `if false {                 return (0, Option::None);`
- `macro_closer_offset_wrong`, case 29:
  - Before: `return (0, Option::Some(inc(i)));`
  - After: `return (0, Option::Some(i));`
- `extent_start_other_shifted`, case 57:
  - Before: `if kind == DECL_OTHER { start } else { inc(head) }`
  - After: `inc(head)`
- `extent_stack_not_reset`, case 45:
  - Before: `let mut i = if kind == DECL_OTHER { start } else { inc(head) };     stack.clear();`
  - After: `let mut i = if kind == DECL_OTHER { start } else { inc(head) };`
- `extent_opaque_ignored`, case 54:
  - Before: `if w32(in t.start, i) >= opaque {`
  - After: `if false {`
- `extent_anchor_ignored`, case 48:
  - Before: `&& anchor(in t, i)`
  - After: `&& false`
- `extent_dot_ignored`, case 51:
  - Before: `dot = pk == k_dot();`
  - After: `dot = false;`
- `extent_uncertainty_cleared`, case 52:
  - Before: `if !stack.is_empty() {                     uncertain = true;`
  - After: `if !stack.is_empty() {                     uncertain = false;`
- `extent_depth_strict`, case 56:
  - Before: `if stack.len() >= l_depth(in lim) {                 return extent_of(13,`
  - After: `if stack.len() > l_depth(in lim) {                 return extent_of(13,`
- `extent_body_end_wrong`, case 45:
  - Before: `return extent_of(0, inc(i), body_start, token_end(in t, i), uncertain);`
  - After: `return extent_of(0, i, body_start, token_end(in t, i), uncertain);`
- `extent_semicolon_skipped`, case 46:
  - Before: `} else if k == k_semi() && body_start == Option::None {`
  - After: `} else if false {`
- `extent_macro_span_wrong`, case 58:
  - Before: `macros.push(token_end(in t, end -% 1));`
  - After: `macros.push(at);`
- `extent_site_limit_wrong`, case 61:
  - Before: `if shl(l_sites(in lim), 1) <= macros.len() {`
  - After: `if shl(l_sites(in lim), 1) < macros.len() {`
- `extent_uncertain_eof_false`, case 49:
  - Before: `!stack.is_empty() || (kind != DECL_OTHER && body_start == Option::None)`
  - After: `false`
- `packed_depth_shift_wrong`, case 67:
  - Before: `field_or(a >> 8, 255, 48)`
  - After: `field_or(a >> 16, 255, 48)`
- `packed_zero_default_wrong`, case 64:
  - Before: `if v == 0 { default } else { v }`
  - After: `v`
- `preflight_source_inclusive`, case 75:
  - Before: `if n > l_source(in lim) {`
  - After: `if n >= l_source(in lim) {`
- `preflight_work_ignored`, case 66:
  - Before: `if n > work {         return 17;`
  - After: `if false {         return 17;`
- `preflight_diagnostics_loose`, case 68:
  - Before: `l_diags(in lim) > 128`
  - After: `l_diags(in lim) > 129`
- `charge_inclusive`, case 67:
  - Before: `if n > work {         return false;`
  - After: `if n >= work {         return false;`
- `charge_does_not_decrease`, case 64:
  - Before: `work = work -% n;`
  - After: `work = work;`
- `site_limit_loose`, case 81:
  - Before: `if sites.len() >= (l_sites(in lim) *% 5) {`
  - After: `if sites.len() > (l_sites(in lim) *% 5) {`
- `site_owner_wrong`, case 82:
  - Before: `sites.push(owner);`
  - After: `sites.push(root);`
- `site_last_owner_wrong`, case 84:
  - Before: `sites.len() -% 2`
  - After: `sites.len() -% 1`
- `range_kind_wrong`, case 76:
  - Before: `r.kind.push(u8_at(in t.kind, i));`
  - After: `r.kind.push(k_eof());`
- `range_start_wrong`, case 76:
  - Before: `r.start.push(u32_at(in t.start, i));`
  - After: `r.start.push(0);`
- `range_context_word_wrong`, case 76:
  - Before: `r.sym.push(u32_at(in t.sym, i));`
  - After: `r.sym.push(0);`
- `range_eof_wrong`, case 80:
  - Before: `r.start.push(narrow(eof));`
  - After: `r.start.push(0);`
- `macro_truncated_returns_end`, case 33:
  - Before: `}     (0, Option::None) }  fn extent_of`
  - After: `}     (0, Option::Some(i)) }  fn extent_of`

## Public recovery package control

In a scratch package with a dependency on the matching `@vesper/front` package, the following public consumer checks the real lexer, recovery and assembly boundary (complete two-declaration source, recovered next-anchor, opaque quote, and explicit error quotas). A linked native build expects 42; this finite public replay is not a universal source or recovery simulation theorem.

```vesper
use @vesper/front::parse_editor_tables;
fn get(in r:ChunkSeq[u64],i:u64)->u64 {r.try_get(i).unwrap_or(18446744073709551615)}
fn case_0()->bool {
    let rows=parse_editor_tables(in "",0,0);
    get(in rows,0)==0 && get(in rows,1)==0 && get(in rows,2)==0
}
fn case_1()->bool {
    let rows=parse_editor_tables(in "fn one()->u64 {1} fn two()->u64 {2}",0,0);
    get(in rows,0)==0 && get(in rows,1)==2 && get(in rows,2)==0
}
fn case_2()->bool {
    let rows=parse_editor_tables(in "fn bad( fn good()->u64 {42}",0,0);
    get(in rows,0)==0 && get(in rows,1)==2
}
fn case_3()->bool {
    let rows=parse_editor_tables(in "fn m()->u64 {quote{a}}",0,0);
    get(in rows,0)==0 && get(in rows,1)==1 && get(in rows,2)==1
}
fn case_4()->bool {
    let rows=parse_editor_tables(in "fn f()->u64 {42}",0,1);
    get(in rows,0)==17 && rows.len()==1
}
fn case_5()->bool {
    let rows=parse_editor_tables(in "",129,0);
    get(in rows,0)==1 && rows.len()==1
}
fn case_6()->bool {
    let rows=parse_editor_tables(in "fn one()->u64 {1} fn two()->u64 {2}",4294967296,0);
    get(in rows,0)==15 && rows.len()==1
}
fn case_7()->bool {
    let rows=parse_editor_tables(in "fn f()->u64 {((1))}",256,0);
    get(in rows,0)==13 && rows.len()==1
}
fn case_8()->bool {
    let rows=parse_editor_tables(in "fn m()->u64 {m!();m!()}",65536,0);
    get(in rows,0)==14 && rows.len()==1
}
fn case_9()->bool {
    let rows=parse_editor_tables(in "fn f()->u64 {42}",0,4294967296);
    get(in rows,0)==11 && rows.len()==1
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
    42
}

```

## Complete source fixture

```vesper
pub const ERROR_BUDGET: u64 = 10;

const DECL_FUNCTION: u64 = 0;

const DECL_STRUCT: u64 = 1;

const DECL_ENUM: u64 = 2;

const DECL_EFFECT: u64 = 3;

const DECL_TRAIT: u64 = 4;

const DECL_IMPL: u64 = 5;

const DECL_MODEL: u64 = 6;

const DECL_USE: u64 = 7;

const DECL_OTHER: u64 = 8;

pub enum TokenSentinel: _ {
    Missing = 255,
}

pub struct Tokens {
    // Kind of each token (discriminant of `TokenKind`).
    kind: ChunkSeq[u8],
    // Start of each token; a token ends where the next starts (lex.ves
    // `token_end`).
    start: ChunkSeq[u32],
    // Interned symbol of an identifier (from 1, bits 0-23) and its
    // contextual word (words.ves, bits 24-31), else 0 (`token_sym`,
    // `token_word`). Filled by `lex`, empty after `lex_raw`.
    sym: ChunkSeq[u32],
    // The interner: open addressing over two-word slots (lex.ves
    // `tag_key`), 64 minus the log2 of the slot count, and each symbol's
    // first spelling and hash.
    slots: ChunkSeq[u64],
    slot_shift: u64,
    sym_start: ChunkSeq[u32],
    sym_end: ChunkSeq[u32],
    sym_hash: ChunkSeq[u64],
    // The lexer stopped at a token or diagnostic limit, and which (1 Tokens,
    // 2 Diagnostics).
    limited: bool,
    limit_kind: u8,
    // `lex_with_limits` refused the limits or the source size (no rows).
    rejected: bool,
    // Set by `read_contract_clauses`: the parser takes the contract clauses
    // that the verifier erases before a build parses the source.
    contracts: bool,
}

copy struct Head {
    kind: u64,
    name: Option[u64],
}

copy struct Extent {
    err: u64,
    end: u64,
    body_start: Option[u64],
    body_end: Option[u64],
    uncertain: bool,
}

pub fn inc(x: u64) -> u64 {
    x +% 1
}

pub fn add(a: u64, b: u64) -> u64 {
    a +% b
}

pub fn narrow(x: u64) -> u32 {
    wrapping_u32(x)
}

pub fn byte(in s: Slice[u8], i: u64) -> u8 {
    match s.try_get(i) {
        Option::Some(b) => b,
        Option::None => 0,
    }
}

pub fn w32(in s: ChunkSeq[u32], i: u64) -> u64 {
    match s.try_get(i) {
        Option::Some(v) => widen_u64(v),
        Option::None => 0,
    }
}

pub fn u64_at(in s: ChunkSeq[u64], i: u64) -> u64 {
    match s.try_get(i) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

pub fn u8_at(in s: ChunkSeq[u8], i: u64) -> u8 {
    match s.try_get(i) {
        Option::Some(b) => b,
        Option::None => 0,
    }
}

pub fn u32_at(in s: ChunkSeq[u32], i: u64) -> u32 {
    match s.try_get(i) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

pub fn shl(x: u64, s: u32) -> u64 {
    x <<% s
}

pub fn tokens_new(len: u64) -> Tokens {
    // 256 slots (two words each), or 32 for a short source (a sugar
    // fragment); `slots_grow` doubles them as symbols arrive.
    let small = len < 1024;
    let mut slots = ChunkSeq::new[u64]();
    slots.resize(if small { 64 } else { 512 }, 0);
    let cap = inc(len >> 2);
    Tokens {
        kind: ChunkSeq::with_capacity[u8](cap),
        start: ChunkSeq::with_capacity[u32](cap),
        sym: ChunkSeq::with_capacity[u32](cap),
        slots,
        slot_shift: if small { 59 } else { 56 },
        sym_start: ChunkSeq::new[u32](),
        sym_end: ChunkSeq::new[u32](),
        sym_hash: ChunkSeq::new[u64](),
        limited: false,
        limit_kind: 0,
        rejected: false,
        contracts: false,
    }
}

pub fn trivia_kind(k: u8) -> bool {
    k <= k_block_comment() || k == k_bom() || k == k_shebang()
}

pub fn token_end(in t: Tokens, i: u64) -> u64 {
    match t.start.try_get(inc(i)) {
        Option::Some(e) => widen_u64(e),
        Option::None => w32(in t.start, i),
    }
}

pub fn k_whitespace() -> u8 { 0 }

pub fn k_comment() -> u8 { 1 }

pub fn k_block_comment() -> u8 { 2 }

pub fn k_upper() -> u8 { 3 }

pub fn k_lower() -> u8 { 4 }

pub fn k_float() -> u8 { 5 }

pub fn k_int() -> u8 { 6 }

pub fn k_string() -> u8 { 7 }

pub fn k_struct() -> u8 { 8 }

pub fn k_enum() -> u8 { 9 }

pub fn k_effect() -> u8 { 10 }

pub fn k_impl() -> u8 { 11 }

pub fn k_fn() -> u8 { 12 }

pub fn k_let() -> u8 { 13 }

pub fn k_copy() -> u8 { 14 }

pub fn k_affine() -> u8 { 15 }

pub fn k_linear() -> u8 { 16 }

pub fn k_mod() -> u8 { 17 }

pub fn k_eff() -> u8 { 18 }

pub fn k_in() -> u8 { 19 }

pub fn k_inout() -> u8 { 20 }

pub fn k_sink() -> u8 { 21 }

pub fn k_self_kw() -> u8 { 22 }

pub fn k_handle() -> u8 { 23 }

pub fn k_state() -> u8 { 24 }

pub fn k_with() -> u8 { 25 }

pub fn k_return() -> u8 { 26 }

pub fn k_match() -> u8 { 27 }

pub fn k_if() -> u8 { 28 }

pub fn k_else() -> u8 { 29 }

pub fn k_true() -> u8 { 30 }

pub fn k_false() -> u8 { 31 }

pub fn k_l_paren() -> u8 { 32 }

pub fn k_r_paren() -> u8 { 33 }

pub fn k_l_brace() -> u8 { 34 }

pub fn k_r_brace() -> u8 { 35 }

pub fn k_l_bracket() -> u8 { 36 }

pub fn k_r_bracket() -> u8 { 37 }

pub fn k_comma() -> u8 { 38 }

pub fn k_semi() -> u8 { 39 }

pub fn k_colon() -> u8 { 40 }

pub fn k_colon_colon() -> u8 { 41 }

pub fn k_dot() -> u8 { 42 }

pub fn k_question() -> u8 { 43 }

pub fn k_at() -> u8 { 44 }

pub fn k_at_at() -> u8 { 45 }

pub fn k_arrow() -> u8 { 46 }

pub fn k_fat_arrow() -> u8 { 47 }

pub fn k_eq() -> u8 { 48 }

pub fn k_plus_eq() -> u8 { 49 }

pub fn k_star_eq() -> u8 { 50 }

pub fn k_slash_eq() -> u8 { 51 }

pub fn k_percent_eq() -> u8 { 52 }

pub fn k_minus_eq() -> u8 { 53 }

pub fn k_plus() -> u8 { 54 }

pub fn k_minus() -> u8 { 55 }

pub fn k_star() -> u8 { 56 }

pub fn k_slash() -> u8 { 57 }

pub fn k_percent() -> u8 { 58 }

pub fn k_eq_eq() -> u8 { 59 }

pub fn k_ne() -> u8 { 60 }

pub fn k_lt() -> u8 { 61 }

pub fn k_le() -> u8 { 62 }

pub fn k_gt() -> u8 { 63 }

pub fn k_ge() -> u8 { 64 }

pub fn k_and() -> u8 { 65 }

pub fn k_or() -> u8 { 66 }

pub fn k_bang() -> u8 { 67 }

pub fn k_pipe() -> u8 { 68 }

pub fn k_error() -> u8 { 69 }

pub fn k_eof() -> u8 { 70 }

pub fn k_dollar() -> u8 { 71 }

pub fn k_tilde() -> u8 { 72 }

pub fn k_pipe_eq() -> u8 { 73 }

pub fn k_amp_eq() -> u8 { 74 }

pub fn k_dot_dot() -> u8 { 75 }

pub fn k_dot_dot_eq() -> u8 { 76 }

pub fn k_amp() -> u8 { 77 }

pub fn k_caret() -> u8 { 78 }

pub fn k_shl() -> u8 { 79 }

pub fn k_backtick() -> u8 { 81 }

pub fn k_shr() -> u8 { 80 }

pub fn k_caret_eq() -> u8 { 82 }

pub fn k_shl_eq() -> u8 { 83 }

pub fn k_shr_eq() -> u8 { 84 }

pub fn k_bom() -> u8 { 85 }

pub fn k_shebang() -> u8 { 86 }

pub fn k_wrap_add() -> u8 { 87 }

pub fn k_wrap_sub() -> u8 { 88 }

pub fn k_wrap_mul() -> u8 { 89 }

pub fn k_wrap_shl() -> u8 { 90 }

pub fn k_wrap_shr() -> u8 { 91 }

pub fn k_cast_widen() -> u8 { 92 }

pub fn k_cast_wrap() -> u8 { 93 }

pub fn k_cast_check() -> u8 { 94 }

pub fn k_sat_add() -> u8 { 95 }

pub fn k_sat_sub() -> u8 { 96 }

pub fn k_sat_mul() -> u8 { 97 }

pub fn k_cast_saturating() -> u8 { 98 }

pub fn k_character() -> u8 { 99 }

pub fn k_byte() -> u8 { 100 }

pub fn k_suffixed_int() -> u8 { 101 }

pub fn k_suffixed_float() -> u8 { 102 }

pub fn k_byte_string() -> u8 { 103 }

pub fn k_coalesce() -> u8 { 104 }

pub fn k_require_some() -> u8 { 105 }

pub fn k_out() -> u8 { 106 }

pub fn k_spec_hash() -> u8 { 107 }

pub fn k_strong_update() -> u8 { 108 }

pub fn k_escrow() -> u8 { 109 }

pub fn k_reap() -> u8 { 110 }

pub fn k_wrap_add_eq() -> u8 { 111 }

pub fn k_wrap_sub_eq() -> u8 { 112 }

pub fn k_wrap_mul_eq() -> u8 { 113 }

pub fn w_use() -> u8 { 1 }

pub fn w_model() -> u8 { 2 }

pub fn w_pub() -> u8 { 3 }

pub fn w_fip() -> u8 { 4 }

pub fn w_trait() -> u8 { 5 }

pub fn w_tiled() -> u8 { 6 }

pub fn w_wire() -> u8 { 7 }

pub fn w_for() -> u8 { 8 }

pub fn w_where() -> u8 { 9 }

pub fn w_as() -> u8 { 10 }

pub fn w_type() -> u8 { 11 }

pub fn w_dim() -> u8 { 12 }

pub fn w_dyn() -> u8 { 13 }

pub fn w_hot() -> u8 { 14 }

pub fn w_cold() -> u8 { 15 }

pub fn w_mut() -> u8 { 16 }

pub fn w_region() -> u8 { 17 }

pub fn w_loop() -> u8 { 18 }

pub fn w_break() -> u8 { 19 }

pub fn w_continue() -> u8 { 20 }

pub fn w_underscore() -> u8 { 21 }

pub fn w_load_tile_vec() -> u8 { 22 }

pub fn w_col_get() -> u8 { 23 }

pub fn w_col_set() -> u8 { 24 }

pub fn w_super() -> u8 { 25 }

pub fn w_const() -> u8 { 26 }

pub fn w_test() -> u8 { 27 }

pub fn w_test_case() -> u8 { 28 }

pub fn w_while() -> u8 { 29 }

pub fn w_TiledSeq() -> u8 { 50 }

pub fn w_from_bits() -> u8 { 45 }

pub fn w_alias() -> u8 { 46 }

pub fn w_case() -> u8 { 47 }

pub fn w_derive() -> u8 { 48 }

pub fn w_export() -> u8 { 49 }

pub fn w_mod() -> u8 { 54 }

pub fn w_Region() -> u8 { 55 }

pub fn w_fuzz_prop() -> u8 { 57 }

pub fn w_capability() -> u8 { 59 }

pub fn w_sys() -> u8 { 60 }

pub fn w_Arbitrary() -> u8 { 58 }

fn l_source(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 0)
}

fn l_tokens(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 1)
}

fn l_diags(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 2)
}

fn l_depth(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 3)
}

fn l_sites(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 4)
}

fn l_decls(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 5)
}

fn l_work(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 6)
}

fn l_ident(in lim: ChunkSeq[u64]) -> u64 {
    u64_at(in lim, 7)
}

pub fn editor_limits(a: u64, b: u64) -> ChunkSeq[u64] {
    let mut lim = ChunkSeq::new[u64]();
    lim.push(131072);
    lim.push(field_or(b >> 32, 4294967295, 16384));
    lim.push(field_or(a, 255, 64));
    lim.push(field_or(a >> 8, 255, 48));
    lim.push(field_or(a >> 16, 65535, 256));
    lim.push(field_or(a >> 32, 65535, 256));
    lim.push(field_or(b, 4294967295, 16777216));
    lim.push(field_or(a >> 48, 65535, 256));
    lim
}

fn field_or(x: u64, mask: u64, default: u64) -> u64 {
    let v = x & mask;
    if v == 0 { default } else { v }
}

fn preflight(in lim: ChunkSeq[u64], n: u64, work: u64) -> u64 {
    // `Limits::HARD`.
    if l_source(in lim) > 1048576
        || l_tokens(in lim) > 65536
        || l_diags(in lim) > 128
        || l_depth(in lim) > 128
        || l_depth(in lim) == 0
        || l_sites(in lim) > 4096
        || l_decls(in lim) > 4096
        || work > 134217728
        || l_ident(in lim) > 1024
    {
        return 1;
    }
    if n > l_source(in lim) {
        return ERROR_BUDGET;
    }
    if n > work {
        return 17;
    }
    0
}

fn charge(inout work: u64, n: u64) -> bool {
    if n > work {
        return false;
    }
    work = work -% n;
    true
}

fn kind_at(in t: Tokens, i: u64) -> u8 {
    match t.kind.try_get(i) {
        Option::Some(k) => k,
        Option::None => k_eof(),
    }
}

fn last(in t: Tokens) -> u64 {
    t.kind.len() -% 1
}

fn next(in t: Tokens, i: u64) -> u64 {
    let mut j = i;
    loop {
        if j >= last(in t) || !trivia_kind(kind_at(in t, j)) {
            return j;
        }
        j = inc(j);
    }
}

fn word(in t: Tokens, i: u64, w: u8) -> bool {
    kind_at(in t, i) == k_lower() && i < t.sym.len() && (w32(in t.sym, i) >> 24) == widen_u64(w)
}

fn is_mode(k: u8) -> bool {
    k == k_copy() || k == k_affine() || k == k_linear()
}

fn is_type(k: u8) -> bool {
    k == k_struct() || k == k_enum() || k == k_effect()
}

fn past_tiled(in t: Tokens, at: u64) -> u64 {
    if !word(in t, at, w_tiled()) || kind_at(in t, next(in t, inc(at))) != k_l_paren() {
        return at;
    }
    let mut i = inc(next(in t, inc(at)));
    loop {
        if i >= last(in t) || kind_at(in t, i) == k_r_paren() {
            break;
        }
        i = inc(i);
    }
    if kind_at(in t, i) != k_r_paren() {
        return at;
    }
    next(in t, inc(i))
}

fn prefix(in t: Tokens, at: u64) -> Option[Head] {
    let mut i = past_tiled(in t, at);
    if is_mode(kind_at(in t, i)) {
        i = next(in t, inc(i));
    }
    let mut saw_fip = false;
    if kind_at(in t, i) == k_at() && word(in t, next(in t, inc(i)), w_fip()) {
        saw_fip = true;
        i = next(in t, inc(next(in t, inc(i))));
    }
    if word(in t, i, w_pub()) {
        i = past_tiled(in t, next(in t, inc(i)));
        if !saw_fip && kind_at(in t, i) == k_at() && word(in t, next(in t, inc(i)), w_fip()) {
            saw_fip = true;
            i = next(in t, inc(next(in t, inc(i))));
        }
        if !saw_fip && is_mode(kind_at(in t, i)) {
            i = next(in t, inc(i));
            if !is_type(kind_at(in t, i)) {
                return Option::None;
            }
        }
        let k = kind_at(in t, i);
        if k != k_fn()
            && (saw_fip || (!is_type(k) && !word(in t, i, w_trait()) && !word(in t, i, w_model())))
        {
            return Option::None;
        }
    }
    let k = kind_at(in t, i);
    if saw_fip && k != k_fn() {
        return Option::None;
    }
    let after = next(in t, inc(i));
    let n = if k == k_effect() && word(in t, after, w_alias()) {
        next(in t, inc(after))
    } else {
        after
    };
    let (kind, name_kind): (u64, u8) = if k == k_fn() {
        (DECL_FUNCTION, k_lower())
    } else if k == k_struct() {
        (DECL_STRUCT, k_upper())
    } else if k == k_enum() {
        (DECL_ENUM, k_upper())
    } else if k == k_effect() {
        (DECL_EFFECT, k_upper())
    } else if k == k_impl() {
        (DECL_IMPL, TokenSentinel::Missing)
    } else if word(in t, i, w_trait()) {
        (DECL_TRAIT, k_upper())
    } else if word(in t, i, w_model()) {
        (DECL_MODEL, k_upper())
    } else if word(in t, i, w_use()) {
        (DECL_USE, TokenSentinel::Missing)
    } else {
        return Option::None;
    };
    let nk = kind_at(in t, n);
    let name = if name_kind != TokenSentinel::Missing
        && (nk == name_kind || (kind == DECL_FUNCTION && nk == k_self_kw()))
    {
        Option::Some(n)
    } else {
        Option::None
    };
    Option::Some(Head { kind, name })
}

fn anchor(in t: Tokens, at: u64) -> bool {
    match prefix(in t, at) {
        Option::Some(head) => {
            if head.kind == DECL_IMPL {
                true
            } else if head.kind == DECL_USE {
                word(in t, next(in t, inc(at)), w_model())
            } else {
                head.name != Option::None
            }
        },
        Option::None => false,
    }
}

fn closing(k: u8) -> u8 {
    if k == k_l_paren() {
        k_r_paren()
    } else if k == k_l_bracket() {
        k_r_bracket()
    } else if k == k_l_brace() {
        k_r_brace()
    } else {
        TokenSentinel::Missing
    }
}

fn is_closer(k: u8) -> bool {
    k == k_r_brace() || k == k_r_paren() || k == k_r_bracket()
}

fn spelled(in b: Slice[u8], in t: Tokens, i: u64, in s: Slice[u8]) -> bool {
    let start = w32(in t.start, i);
    if (token_end(in t, i) -% start) != s.len() {
        return false;
    }
    for j in 0..s.len() {
        if byte(in b, add(start, j)) != byte(in s, j) {
            return false;
        }
    }
    true
}

fn macro_start(in b: Slice[u8], in t: Tokens, at: u64) -> Option[u64] {
    let k = kind_at(in t, at);
    if k != k_lower() && k != k_upper() {
        return Option::None;
    }
    let n = next(in t, inc(at));
    if kind_at(in t, n) == k_bang() {
        let open = next(in t, inc(n));
        if closing(kind_at(in t, open)) != TokenSentinel::Missing {
            return Option::Some(open);
        }
        return Option::None;
    }
    if k == k_lower()
        && kind_at(in t, n) == k_l_brace()
        && (spelled(in b, in t, at, in "quote".as_bytes())
            || spelled(in b, in t, at, in "quasiquote".as_bytes())
            || spelled(in b, in t, at, in "syntax_quote".as_bytes()))
    {
        return Option::Some(n);
    }
    Option::None
}

fn macro_end(
    in t: Tokens,
    in lim: ChunkSeq[u64],
    open: u64,
    limit: u64,
    inout work: u64,
    inout stack: ChunkSeq[u8],
) -> (u64, Option[u64]) {
    stack.clear();
    stack.push(closing(kind_at(in t, open)));
    let mut i = inc(open);
    loop {
        if i >= limit {
            break;
        }
        if !charge(inout work, 1) {
            return (17, Option::None);
        }
        let k = kind_at(in t, i);
        let c = closing(k);
        if c != TokenSentinel::Missing {
            if stack.len() >= l_depth(in lim) {
                return (13, Option::None);
            }
            stack.push(c);
        } else if is_closer(k) {
            let n = stack.len();
            let top = if n == 0 {
                TokenSentinel::Missing
            } else {
                u8_at(in stack, n -% 1)
            };
            if n != 0 {
                stack.truncate(n -% 1);
            }
            if top != k {
                return (0, Option::None);
            }
            if n == 1 {
                return (0, Option::Some(inc(i)));
            }
        }
        i = inc(i);
    }
    (0, Option::None)
}

fn extent_of(
    err: u64,
    end: u64,
    body_start: Option[u64],
    body_end: u64,
    uncertain: bool,
) -> Extent {
    Extent {
        err,
        end,
        body_start,
        body_end: match body_start {
            Option::Some(_) => Option::Some(body_end),
            Option::None => Option::None,
        },
        uncertain,
    }
}

fn extent(
    in b: Slice[u8],
    in t: Tokens,
    in lim: ChunkSeq[u64],
    start: u64,
    kind: u64,
    opaque: u64,
    inout work: u64,
    inout macros: ChunkSeq[u64],
    inout stack: ChunkSeq[u8],
    inout macro_stack: ChunkSeq[u8],
) -> Extent {
    let n = b.len();
    let eof = last(in t);
    let mut head = past_tiled(in t, start);
    if is_mode(kind_at(in t, head)) {
        head = next(in t, inc(head));
    }
    if kind_at(in t, head) == k_at() && word(in t, next(in t, inc(head)), w_fip()) {
        head = next(in t, inc(next(in t, inc(head))));
    }
    if word(in t, head, w_pub()) {
        head = past_tiled(in t, next(in t, inc(head)));
        if kind_at(in t, head) == k_at() && word(in t, next(in t, inc(head)), w_fip()) {
            head = next(in t, inc(next(in t, inc(head))));
        } else if is_mode(kind_at(in t, head)) {
            head = next(in t, inc(head));
        }
    }
    let mut i = if kind == DECL_OTHER { start } else { inc(head) };
    stack.clear();
    let mut body_start: Option[u64] = Option::None;
    let mut uncertain = false;
    loop {
        if i >= eof {
            break;
        }
        if !charge(inout work, 1) {
            return extent_of(17, 0, Option::None, 0, false);
        }
        if w32(in t.start, i) >= opaque {
            return extent_of(0, eof, body_start, n, true);
        }
        let open = macro_start(in b, in t, i);
        if let Option::Some(open) = open {
            let (e, found) = macro_end(in t, in lim, open, eof, inout work, inout macro_stack);
            if e != 0 {
                return extent_of(e, 0, Option::None, 0, false);
            }
            let at = w32(in t.start, i);
            let end = found.unwrap_or(eof);
            if shl(l_sites(in lim), 1) <= macros.len() {
                return extent_of(14, 0, Option::None, 0, false);
            }
            macros.push(at);
            macros.push(token_end(in t, end -% 1));
            if end == eof && kind_at(in t, end -% 1) != closing(kind_at(in t, open)) {
                return extent_of(0, end, body_start, n, true);
            }
            i = end;
            continue;
        }
        let k = kind_at(in t, i);
        if !trivia_kind(k)
            && (kind == DECL_FUNCTION || body_start == Option::None)
            && anchor(in t, i)
        {
            return extent_of(0, i, body_start, w32(in t.start, i), true);
        }
        if k == k_l_brace() && body_start == Option::None {
            // The body opens unless the brace follows a `.`.
            let mut prev = i;
            let mut dot = false;
            loop {
                if prev <= start {
                    break;
                }
                prev = prev -% 1;
                let pk = kind_at(in t, prev);
                if !trivia_kind(pk) {
                    dot = pk == k_dot();
                    break;
                }
            }
            if !dot {
                if !stack.is_empty() {
                    uncertain = true;
                    stack.clear();
                }
                body_start = Option::Some(w32(in t.start, i));
                stack.push(k_r_brace());
                i = inc(i);
                continue;
            }
        }
        let c = closing(k);
        if c != TokenSentinel::Missing {
            if stack.len() >= l_depth(in lim) {
                return extent_of(13, 0, Option::None, 0, false);
            }
            stack.push(c);
        } else if is_closer(k) {
            let sn = stack.len();
            if sn != 0 && u8_at(in stack, sn -% 1) == k {
                stack.truncate(sn -% 1);
                if body_start != Option::None && sn == 1 {
                    return extent_of(0, inc(i), body_start, token_end(in t, i), uncertain);
                }
            } else {
                uncertain = true;
            }
        } else if k == k_semi() && body_start == Option::None {
            return extent_of(0, inc(i), Option::None, 0, uncertain);
        }
        i = inc(i);
    }
    extent_of(
        0,
        i,
        body_start,
        n,
        !stack.is_empty() || (kind != DECL_OTHER && body_start == Option::None),
    )
}

fn push_site(
    inout sites: ChunkSeq[u64],
    in lim: ChunkSeq[u64],
    start: u64,
    end: u64,
    kind: u64,
    owner: u64,
    root: u64,
) -> bool {
    if sites.len() >= (l_sites(in lim) *% 5) {
        return false;
    }
    sites.push(start);
    sites.push(end);
    sites.push(kind);
    sites.push(owner);
    sites.push(root);
    true
}

fn last_site_owned(in sites: ChunkSeq[u64], owner: u64) -> bool {
    !sites.is_empty() && u64_at(in sites, sites.len() -% 2) == owner
}

pub fn ranged_tokens(in t: Tokens, start: u64, end: u64, eof: u64) -> Tokens {
    let mut r = tokens_new(0);
    // Reversed ranges have no rows. Avoid computing a wrapped capacity.
    if start < end {
        r.kind = ChunkSeq::with_capacity[u8](inc(end -% start));
    }
    for i in start..end {
        r.kind.push(u8_at(in t.kind, i));
        r.start.push(u32_at(in t.start, i));
        r.sym.push(u32_at(in t.sym, i));
    }
    r.kind.push(k_eof());
    r.start.push(narrow(eof));
    r.sym.push(0);
    r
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


fn make_tokens(in raw: Slice[u64]) -> Tokens {
    let mut t=tokens_new(0);
    for i in 0..(raw.len()/3) {
        let base=i*%3;
        t.kind.push(wrapping_u8(raw.try_get(base).unwrap_or(0)));
        t.start.push(wrapping_u32(raw.try_get(base+%1).unwrap_or(0)));
        t.sym.push(wrapping_u32(raw.try_get(base+%2).unwrap_or(0)));
    }
    t
}

fn bool_word(b: bool) -> u64 {if b {1}else{0}}

fn option_words(inout obs: ChunkSeq[u64], value: Option[u64]) {
    match value {
        Option::Some(v) => {obs.push(1);obs.push(v);},
        Option::None => {obs.push(0);obs.push(0);},
    }
}
fn bytes_words(inout obs: ChunkSeq[u64], in xs: ChunkSeq[u8]) {
    obs.push(xs.len());
    for x in xs {obs.push(widen_u64(x));}
}
fn array_words(inout obs: ChunkSeq[u64], in xs: ChunkSeq[u64]) {
    obs.push(xs.len());
    for x in xs {obs.push(x);}
}
fn observe_prefix(in raw:Slice[u64],in b:Slice[u8],at:u64)->ChunkSeq[u64] {
    let t=make_tokens(in raw);
    let mut obs=ChunkSeq::new[u64]();
    match prefix(in t,at) {
        Option::Some(h) => {obs.push(1);obs.push(h.kind);option_words(inout obs,h.name);},
        Option::None => {obs.push(0);obs.push(0);option_words(inout obs,Option::None);},
    }
    obs.push(bool_word(anchor(in t,at)));
    option_words(inout obs,macro_start(in b,in t,at));
    obs.push(past_tiled(in t,at));
    obs
}
fn fixture_limits(depth:u64,site:u64)->ChunkSeq[u64] {
    let base=editor_limits(0,0);
    let mut rows=ChunkSeq::new[u64]();
    for i in 0..base.len(){
        rows.push(if i==3 {depth} else if i==4 {site} else {base.try_get(i).unwrap_or(0)});
    }
    rows
}
fn observe_macro(in raw:Slice[u64],open:u64,limit:u64,initial:u64,depth:u64)->ChunkSeq[u64] {
    let t=make_tokens(in raw);
    let lim=fixture_limits(depth,256);
    let mut stack=ChunkSeq::new[u8]();
    stack.push(99);
    let mut work=initial;
    let (err,found)=macro_end(in t,in lim,open,limit,inout work,inout stack);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(err);
    option_words(inout obs,found);
    obs.push(work);
    bytes_words(inout obs,in stack);
    obs
}
fn observe_extent(in raw:Slice[u64],in b:Slice[u8],start:u64,kind:u64,opaque:u64,initial:u64,depth:u64,site:u64)->ChunkSeq[u64] {
    let t=make_tokens(in raw);
    let lim=fixture_limits(depth,site);
    let mut work=initial;
    let mut macros=ChunkSeq::new[u64]();
    let mut stack=ChunkSeq::new[u8]();
    stack.push(99);
    let mut macro_stack=ChunkSeq::new[u8]();
    macro_stack.push(98);
    let e=extent(in b,in t,in lim,start,kind,opaque,inout work,inout macros,inout stack,inout macro_stack);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(e.err);
    obs.push(e.end);
    option_words(inout obs,e.body_start);
    option_words(inout obs,e.body_end);
    obs.push(bool_word(e.uncertain));
    obs.push(work);
    array_words(inout obs,in macros);
    bytes_words(inout obs,in stack);
    bytes_words(inout obs,in macro_stack);
    obs
}
fn observe_limits(a:u64,b:u64,n:u64,initial:u64,cost:u64)->ChunkSeq[u64] {
    let lim=editor_limits(a,b);
    let mut obs=ChunkSeq::new[u64]();
    for i in 0..lim.len(){obs.push(lim.try_get(i).unwrap_or(0));}
    obs.push(preflight(in lim,n,initial));
    let mut work=initial;
    let ok=charge(inout work,cost);
    obs.push(bool_word(ok));
    obs.push(work);
    obs
}
fn observe_range(in raw:Slice[u64],start:u64,end:u64,eof:u64)->ChunkSeq[u64] {
    let t=make_tokens(in raw);
    let rows=ranged_tokens(in t,start,end,eof);
    let mut obs=ChunkSeq::new[u64]();
    obs.push(rows.kind.len());
    for i in 0..rows.kind.len() {
        obs.push(widen_u64(rows.kind.try_get(i).unwrap_or(0)));
        obs.push(widen_u64(rows.start.try_get(i).unwrap_or(0)));
        obs.push(widen_u64(rows.sym.try_get(i).unwrap_or(0)));
    }
    obs
}
fn observe_sites(cap:u64,in req:Slice[u64],owner:u64)->ChunkSeq[u64] {
    let lim=fixture_limits(48,cap);
    let mut sites=ChunkSeq::new[u64]();
    let mut obs=ChunkSeq::new[u64]();
    for i in 0..(req.len()/5) {
        let j=i*%5;
        let ok=push_site(inout sites,in lim,req.try_get(j).unwrap_or(0),req.try_get(j+%1).unwrap_or(0),req.try_get(j+%2).unwrap_or(0),req.try_get(j+%3).unwrap_or(0),req.try_get(j+%4).unwrap_or(0));
        obs.push(bool_word(ok));
    }
    obs.push(bool_word(last_site_owned(in sites,owner)));
    array_words(inout obs,in sites);
    obs
}
fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}

// case 0: ordinary function
fn case_0()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000020000000000000000600000000000000000000000000000021000000000000000700000000000000000000000000000022000000000000000800000000000000000000000000000023000000000000000900000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f28297b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: missing function name
fn case_1()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000200000000000000003000000000000000000000000000000460000000000000004000000000000000000000000000000");
    let b=bytes_from_hex(in "666e2028");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: function self keyword
fn case_2()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000160000000000000003000000000000000000000000000000200000000000000007000000000000000000000000000000210000000000000008000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "666e2073656c662829");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: copy struct
fn case_3()->bool {
    let raw=words_from_hex(in "0e000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000008000000000000000500000000000000000000000000000000000000000000000b00000000000000000000000000000003000000000000000c00000000000000000000000000000027000000000000000f000000000000000000000000000000460000000000000010000000000000000000000000000000");
    let b=bytes_from_hex(in "636f70792073747275637420466f6f3b");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000100000000000000010000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: public affine enum
fn case_4()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000000f000000000000000400000000000000000000000000000000000000000000000a00000000000000000000000000000009000000000000000b00000000000000000000000000000000000000000000000f000000000000000000000000000000030000000000000010000000000000000000000000000000460000000000000013000000000000000000000000000000");
    let b=bytes_from_hex(in "70756220616666696e6520656e756d20466f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000200000000000000010000000000000006000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: mode before public fn
fn case_5()->bool {
    let raw=words_from_hex(in "10000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000004000000000000000700000000000000000000030000000000000000000000000a0000000000000000000000000000000c000000000000000b00000000000000000000000000000000000000000000000d00000000000000000000000000000004000000000000000e000000000000000000000000000000460000000000000011000000000000000000000000000000");
    let b=bytes_from_hex(in "6c696e6561722070756220666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000006000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: public mode fn refused
fn case_6()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000000e00000000000000040000000000000000000000000000000000000000000000080000000000000000000000000000000c000000000000000900000000000000000000000000000000000000000000000b00000000000000000000000000000004000000000000000c00000000000000000000000000000046000000000000000f000000000000000000000000000000");
    let b=bytes_from_hex(in "70756220636f707920666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: effect alias
fn case_7()->bool {
    let raw=words_from_hex(in "0a0000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000040000000000000007000000000000000000002e0000000000000000000000000c00000000000000000000000000000003000000000000000d000000000000000000000000000000460000000000000011000000000000000000000000000000");
    let b=bytes_from_hex(in "65666665637420616c69617320486f7374");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000300000000000000010000000000000004000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: impl unnamed is anchor
fn case_8()->bool {
    let raw=words_from_hex(in "0b000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000003000000000000000500000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "696d706c205468696e67");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000500000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: trait names
fn case_9()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000050000000000000000000000000500000000000000000000000000000003000000000000000600000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "7472616974204d795472616974");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000400000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: model names
fn case_10()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000020000000000000000000000000500000000000000000000000000000003000000000000000600000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "6d6f64656c204d794d6f64656c");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000600000000000000010000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: model use anchor
fn case_11()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000010000000000000000000000000300000000000000000000000000000004000000000000000400000000000000000000020000000000000000000000000900000000000000000000000000000003000000000000000a000000000000000000000000000000460000000000000011000000000000000000000000000000");
    let b=bytes_from_hex(in "757365206d6f64656c204d794d6f64656c");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000700000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: plain use not anchor
fn case_12()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000100000000000000000000000003000000000000000000000000000000030000000000000004000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "757365205468696e67");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: public use declined
fn case_13()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000030000000000000000000000000300000000000000000000000000000004000000000000000400000000000000000000010000000000000000000000000700000000000000000000000000000003000000000000000800000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "70756220757365205468696e67");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: fip function
fn case_14()->bool {
    let raw=words_from_hex(in "2c00000000000000000000000000000000000000000000000400000000000000010000000000000000000004000000000000000000000000040000000000000000000000000000000c000000000000000500000000000000000000000000000000000000000000000700000000000000000000000000000004000000000000000800000000000000000000000000000046000000000000000b000000000000000000000000000000");
    let b=bytes_from_hex(in "4066697020666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000005000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: fip struct refused
fn case_15()->bool {
    let raw=words_from_hex(in "2c000000000000000000000000000000000000000000000004000000000000000100000000000000000000040000000000000000000000000400000000000000000000000000000008000000000000000500000000000000000000000000000000000000000000000b00000000000000000000000000000003000000000000000c00000000000000000000000000000046000000000000000f000000000000000000000000000000");
    let b=bytes_from_hex(in "406669702073747275637420466f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: public fip function
fn case_16()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000002c00000000000000040000000000000000000000000000000400000000000000050000000000000000000004000000000000000000000000080000000000000000000000000000000c000000000000000900000000000000000000000000000000000000000000000b00000000000000000000000000000004000000000000000c00000000000000000000000000000046000000000000000f000000000000000000000000000000");
    let b=bytes_from_hex(in "707562204066697020666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000007000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: tiled qualifier
fn case_17()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000006000000002000000000000000050000000000000000000000000000000600000000000000060000000000000000000000000000002100000000000000070000000000000000000000000000000000000000000000080000000000000000000000000000000c000000000000000900000000000000000000000000000000000000000000000b00000000000000000000000000000004000000000000000c00000000000000000000000000000046000000000000000f000000000000000000000000000000");
    let b=bytes_from_hex(in "74696c656428342920666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000007000000000000000100000000000000000000000000000000000000000000000500000000000000");
    same_words(in actual,in expected)
}

// case 18: unclosed tiled
fn case_18()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000006000000002000000000000000050000000000000000000000000000000600000000000000060000000000000000000000000000000000000000000000070000000000000000000000000000000c000000000000000800000000000000000000000000000000000000000000000a00000000000000000000000000000004000000000000000b00000000000000000000000000000046000000000000000e000000000000000000000000000000");
    let b=bytes_from_hex(in "74696c6564283420666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 19: pub tiled
fn case_19()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000030000000000000000000000000300000000000000000000000000000004000000000000000400000000000000000000060000000020000000000000000900000000000000000000000000000006000000000000000a00000000000000000000000000000021000000000000000b00000000000000000000000000000000000000000000000c0000000000000000000000000000000c000000000000000d00000000000000000000000000000000000000000000000f000000000000000000000000000000040000000000000010000000000000000000000000000000460000000000000013000000000000000000000000000000");
    let b=bytes_from_hex(in "7075622074696c656428342920666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000009000000000000000100000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 20: named macro token
fn case_20()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000000000000430000000000000004000000000000000000000000000000200000000000000005000000000000000000000000000000060000000000000006000000000000000000000000000000210000000000000007000000000000000000000000000000460000000000000008000000000000000000000000000000");
    let b=bytes_from_hex(in "6d616b6521283129");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 21: uppercase macro token
fn case_21()->bool {
    let raw=words_from_hex(in "030000000000000000000000000000000000000000000000430000000000000004000000000000000000000000000000240000000000000005000000000000000000000000000000060000000000000006000000000000000000000000000000250000000000000007000000000000000000000000000000460000000000000008000000000000000000000000000000");
    let b=bytes_from_hex(in "4d616b65215b315d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 22: non-delimiter macro after bang
fn case_22()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000000000000430000000000000004000000000000000000000000000000060000000000000005000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let b=bytes_from_hex(in "6d616b652131");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 23: quote brace
fn case_23()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000220000000000000006000000000000000000000000000000230000000000000007000000000000000000000000000000460000000000000008000000000000000000000000000000");
    let b=bytes_from_hex(in "71756f7465207b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 24: quasiquote brace
fn case_24()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000000000000022000000000000000a00000000000000000000000000000023000000000000000b00000000000000000000000000000046000000000000000c000000000000000000000000000000");
    let b=bytes_from_hex(in "717561736971756f74657b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 25: syntax_quote brace
fn case_25()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000000000000022000000000000000c00000000000000000000000000000023000000000000000d00000000000000000000000000000046000000000000000e000000000000000000000000000000");
    let b=bytes_from_hex(in "73796e7461785f71756f74657b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 26: ordinary name brace not quote
fn case_26()->bool {
    let raw=words_from_hex(in "04000000000000000000000000000000000000000000000022000000000000000900000000000000000000000000000023000000000000000a00000000000000000000000000000046000000000000000b000000000000000000000000000000");
    let b=bytes_from_hex(in "736f6d657468696e677b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 27: case-sensitive quote does not match
fn case_27()->bool {
    let raw=words_from_hex(in "030000000000000000000000000000000000000000000000220000000000000005000000000000000000000000000000230000000000000006000000000000000000000000000000460000000000000007000000000000000000000000000000");
    let b=bytes_from_hex(in "51756f74657b7d");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),0);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 28: explicit starting token after trivia
fn case_28()->bool {
    let raw=words_from_hex(in "0000000000000000000000000000000000000000000000000c0000000000000001000000000000000000000000000000000000000000000003000000000000000000000000000000040000000000000004000000000000000000000000000000460000000000000007000000000000000000000000000000");
    let b=bytes_from_hex(in "20666e20666f6f");
    let actual=observe_prefix(in raw.as_slice(),in b.as_slice(),1);
    let expected=words_from_hex(in "01000000000000000000000000000000010000000000000003000000000000000100000000000000000000000000000000000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 29: single pair
fn case_29()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000210000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,10,4);
    let expected=words_from_hex(in "00000000000000000100000000000000020000000000000009000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 30: nested mixed pairs
fn case_30()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000240000000000000001000000000000000000000000000000220000000000000002000000000000000000000000000000230000000000000003000000000000000000000000000000250000000000000004000000000000000000000000000000210000000000000005000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,6,10,4);
    let expected=words_from_hex(in "00000000000000000100000000000000060000000000000005000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 31: first wrong closer pops expectation
fn case_31()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000250000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,10,4);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000009000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 32: nested wrong closer leaves outer stack
fn case_32()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000240000000000000001000000000000000000000000000000230000000000000002000000000000000000000000000000210000000000000003000000000000000000000000000000460000000000000004000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,4,10,4);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000080000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 33: truncated nested macro
fn case_33()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000240000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,10,4);
    let expected=words_from_hex(in "0000000000000000000000000000000000000000000000000900000000000000020000000000000021000000000000002500000000000000");
    same_words(in actual,in expected)
}

// case 34: limit excludes matching closer
fn case_34()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000210000000000000002000000000000000000000000000000460000000000000003000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,10,4);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000090000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 35: exact work closes
fn case_35()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000210000000000000002000000000000000000000000000000460000000000000003000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,3,2,4);
    let expected=words_from_hex(in "00000000000000000100000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 36: zero work refuses before closer
fn case_36()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000210000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,0,4);
    let expected=words_from_hex(in "110000000000000000000000000000000000000000000000000000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 37: one work then refusal
fn case_37()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000210000000000000002000000000000000000000000000000460000000000000003000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,3,1,4);
    let expected=words_from_hex(in "110000000000000000000000000000000000000000000000000000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 38: depth refuses nested open after charge
fn case_38()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000240000000000000001000000000000000000000000000000250000000000000002000000000000000000000000000000210000000000000003000000000000000000000000000000460000000000000004000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,4,8,1);
    let expected=words_from_hex(in "0d0000000000000000000000000000000000000000000000070000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 39: depth exact accepts nested
fn case_39()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000240000000000000001000000000000000000000000000000250000000000000002000000000000000000000000000000210000000000000003000000000000000000000000000000460000000000000004000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,4,8,2);
    let expected=words_from_hex(in "00000000000000000100000000000000040000000000000005000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 40: zero depth still seeds initial opener
fn case_40()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000210000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,3,0);
    let expected=words_from_hex(in "00000000000000000100000000000000020000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 41: raw non opener seeds missing
fn case_41()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000000000000210000000000000001000000000000000000000000000000460000000000000002000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,2,3,2);
    let expected=words_from_hex(in "00000000000000000000000000000000000000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 42: close after trivia counts each token
fn case_42()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000020000000000000002000000000000000000000000000000210000000000000007000000000000000000000000000000460000000000000008000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,4,5,2);
    let expected=words_from_hex(in "00000000000000000100000000000000040000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 43: nonzero open offset
fn case_43()->bool {
    let raw=words_from_hex(in "040000000000000000000000000000000000000000000000430000000000000004000000000000000000000000000000240000000000000005000000000000000000000000000000040000000000000006000000000000000000000000000000250000000000000007000000000000000000000000000000270000000000000008000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),2,6,6,2);
    let expected=words_from_hex(in "00000000000000000100000000000000050000000000000004000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 44: open at final token no scan
fn case_44()->bool {
    let raw=words_from_hex(in "200000000000000000000000000000000000000000000000460000000000000001000000000000000000000000000000");
    let actual=observe_macro(in raw.as_slice(),0,1,6,2);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000060000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 45: complete function body
fn case_45()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000020000000000000000600000000000000000000000000000021000000000000000700000000000000000000000000000022000000000000000800000000000000000000000000000023000000000000000900000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f28297b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,10,30,6,4);
    let expected=words_from_hex(in "000000000000000007000000000000000100000000000000080000000000000001000000000000000a00000000000000000000000000000018000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 46: declaration semicolon extent
fn case_46()->bool {
    let raw=words_from_hex(in "08000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000003000000000000000700000000000000000000000000000027000000000000000a00000000000000000000000000000000000000000000000b0000000000000000000000000000000c000000000000000c00000000000000000000000000000000000000000000000e00000000000000000000000000000004000000000000000f000000000000000000000000000000460000000000000014000000000000000000000000000000");
    let b=bytes_from_hex(in "73747275637420466f6f3b20666e206f74686572");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,1,20,30,6,4);
    let expected=words_from_hex(in "00000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 47: missing function body interrupted at next declaration
fn case_47()->bool {
    let raw=words_from_hex(in "0c00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000000030000000000000000000000000000002000000000000000060000000000000000000000000000002100000000000000070000000000000000000000000000000000000000000000080000000000000000000000000000000c000000000000000900000000000000000000000000000000000000000000000b00000000000000000000000000000004000000000000000c000000000000000000000000000000220000000000000010000000000000000000000000000000230000000000000011000000000000000000000000000000460000000000000012000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f282920666e206e6578747b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,18,30,6,4);
    let expected=words_from_hex(in "000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000018000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 48: missing function closing brace interrupted
fn case_48()->bool {
    let raw=words_from_hex(in "0c00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000000030000000000000000000000000000002000000000000000060000000000000000000000000000002100000000000000070000000000000000000000000000002200000000000000080000000000000000000000000000000000000000000000090000000000000000000000000000000c000000000000000a00000000000000000000000000000000000000000000000c00000000000000000000000000000004000000000000000d000000000000000000000000000000220000000000000011000000000000000000000000000000230000000000000012000000000000000000000000000000460000000000000013000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f28297b20666e206e6578747b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,19,30,6,4);
    let expected=words_from_hex(in "000000000000000007000000000000000100000000000000080000000000000001000000000000000a000000000000000100000000000000170000000000000000000000000000000100000000000000230000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 49: unclosed body at EOF is uncertain
fn case_49()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000020000000000000000600000000000000000000000000000021000000000000000700000000000000000000000000000022000000000000000800000000000000000000000000000004000000000000000900000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f28297b78");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,10,30,6,4);
    let expected=words_from_hex(in "000000000000000007000000000000000100000000000000080000000000000001000000000000000a000000000000000100000000000000180000000000000000000000000000000100000000000000230000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 50: unexpected close before body marks uncertain
fn case_50()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000250000000000000006000000000000000000000000000000220000000000000007000000000000000000000000000000230000000000000008000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f5d7b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,9,30,6,4);
    let expected=words_from_hex(in "000000000000000006000000000000000100000000000000070000000000000001000000000000000900000000000000010000000000000019000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 51: dot projected braces not body
fn case_51()->bool {
    let raw=words_from_hex(in "0c00000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000400000000000000030000000000000000000000000000002a000000000000000600000000000000000000000000000022000000000000000700000000000000000000000000000004000000000000000800000000000000000000000000000023000000000000000900000000000000000000000000000022000000000000000a00000000000000000000000000000023000000000000000b00000000000000000000000000000046000000000000000c000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f2e7b787d7b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,12,30,6,4);
    let expected=words_from_hex(in "0000000000000000090000000000000001000000000000000a0000000000000001000000000000000c00000000000000000000000000000016000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 52: body open discards unclosed parameter stack
fn case_52()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000200000000000000006000000000000000000000000000000220000000000000007000000000000000000000000000000230000000000000008000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f287b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,9,30,6,4);
    let expected=words_from_hex(in "000000000000000006000000000000000100000000000000070000000000000001000000000000000900000000000000010000000000000019000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 53: opaque suffix stops before body open
fn case_53()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000020000000000000000600000000000000000000000000000021000000000000000700000000000000000000000000000022000000000000000800000000000000000000000000000023000000000000000900000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f28297b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,8,30,6,4);
    let expected=words_from_hex(in "000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000019000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 54: opaque suffix stops within body
fn case_54()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000220000000000000006000000000000000000000000000000040000000000000007000000000000000000000000000000230000000000000008000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b787d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,7,30,6,4);
    let expected=words_from_hex(in "00000000000000000600000000000000010000000000000006000000000000000100000000000000090000000000000001000000000000001a0000000000000000000000000000000100000000000000230000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 55: work exhaustion before matching body closer
fn case_55()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000220000000000000006000000000000000000000000000000230000000000000007000000000000000000000000000000460000000000000008000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,8,3,6,4);
    let expected=words_from_hex(in "1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000230000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 56: depth refusal for nested delimiter
fn case_56()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000020000000000000000700000000000000000000000000000023000000000000000800000000000000000000000000000021000000000000000900000000000000000000000000000046000000000000000a000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b287d29");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,10,30,1,4);
    let expected=words_from_hex(in "0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0000000000000000000000000000000100000000000000230000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 57: other item semicolon begins at start
fn case_57()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000000000000002700000000000000010000000000000000000000000000000000000000000000020000000000000000000000000000000c0000000000000003000000000000000000000000000000000000000000000005000000000000000000000000000000040000000000000006000000000000000000000000000000460000000000000009000000000000000000000000000000");
    let b=bytes_from_hex(in "783b20666e20666f6f");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,8,9,30,6,4);
    let expected=words_from_hex(in "00000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000001000000000000006200000000000000");
    same_words(in actual,in expected)
}

// case 58: macro inside body complete and span recorded
fn case_58()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000043000000000000000800000000000000000000000000000020000000000000000900000000000000000000000000000004000000000000000a00000000000000000000000000000021000000000000000b00000000000000000000000000000023000000000000000c00000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b6d212878297d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,13,30,6,4);
    let expected=words_from_hex(in "00000000000000000a000000000000000100000000000000060000000000000001000000000000000d0000000000000000000000000000001700000000000000020000000000000007000000000000000c0000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 59: nested quote macro in body
fn case_59()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000022000000000000000c00000000000000000000000000000024000000000000000d00000000000000000000000000000025000000000000000e00000000000000000000000000000023000000000000000f000000000000000000000000000000230000000000000010000000000000000000000000000000460000000000000011000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b71756f74657b5b5d7d7d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,17,30,6,4);
    let expected=words_from_hex(in "00000000000000000a0000000000000001000000000000000600000000000000010000000000000011000000000000000000000000000000160000000000000002000000000000000700000000000000100000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 60: macro no closing delimiter becomes uncertain
fn case_60()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000043000000000000000800000000000000000000000000000020000000000000000900000000000000000000000000000004000000000000000a00000000000000000000000000000046000000000000000b000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b6d212878");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,11,30,6,4);
    let expected=words_from_hex(in "000000000000000008000000000000000100000000000000060000000000000001000000000000000b0000000000000001000000000000001900000000000000020000000000000007000000000000000b000000000000000100000000000000230000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 61: site limit prevents publishing macro span
fn case_61()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000043000000000000000800000000000000000000000000000020000000000000000900000000000000000000000000000021000000000000000a00000000000000000000000000000023000000000000000b00000000000000000000000000000046000000000000000c000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b6d2128297d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,12,30,6,0);
    let expected=words_from_hex(in "0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019000000000000000000000000000000010000000000000023000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 62: macro work refusal preserves partial delimiter stacks
fn case_62()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000043000000000000000800000000000000000000000000000020000000000000000900000000000000000000000000000004000000000000000a00000000000000000000000000000021000000000000000b00000000000000000000000000000023000000000000000c00000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b6d212878297d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,13,5,6,4);
    let expected=words_from_hex(in "1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000230000000000000001000000000000002100000000000000");
    same_words(in actual,in expected)
}

// case 63: macro mismatched closer with later text stops extent at EOF
fn case_63()->bool {
    let raw=words_from_hex(in "0c000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000004000000000000000300000000000000000000000000000022000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000043000000000000000800000000000000000000000000000020000000000000000900000000000000000000000000000025000000000000000a00000000000000000000000000000004000000000000000b00000000000000000000000000000023000000000000000c00000000000000000000000000000046000000000000000d000000000000000000000000000000");
    let b=bytes_from_hex(in "666e20666f6f7b6d21285d787d");
    let actual=observe_extent(in raw.as_slice(),in b.as_slice(),0,0,13,30,6,4);
    let expected=words_from_hex(in "00000000000000000a000000000000000100000000000000060000000000000001000000000000000d0000000000000001000000000000001900000000000000020000000000000007000000000000000d00000000000000010000000000000023000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 64: default packed limits
fn case_64()->bool {
    
    let actual=observe_limits(0,0,100,100,99);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000001000000000000000100000000000000000001000000000001000000000000000000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 65: default source budget boundary
fn case_65()->bool {
    
    let actual=observe_limits(0,0,131073,200000,200001);
    let expected=words_from_hex(in "000002000000000000400000000000004000000000000000300000000000000000010000000000000001000000000000000000010000000000010000000000000a000000000000000000000000000000400d030000000000");
    same_words(in actual,in expected)
}

// case 66: work budget below source
fn case_66()->bool {
    
    let actual=observe_limits(0,0,100,99,0);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000001000000000000000100000000000000000001000000000001000000000000110000000000000001000000000000006300000000000000");
    same_words(in actual,in expected)
}

// case 67: explicit packed fields
fn case_67()->bool {
    
    let actual=observe_limits(2533287675560453,51539607569,7,17,17);
    let expected=words_from_hex(in "00000200000000000c00000000000000050000000000000002000000000000000400000000000000030000000000000011000000000000000900000000000000000000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 68: invalid extra diagnostic count precedes overrun
fn case_68()->bool {
    
    let actual=observe_limits(129,0,999999,1,1);
    let expected=words_from_hex(in "00000200000000000040000000000000810000000000000030000000000000000001000000000000000100000000000000000001000000000001000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 69: invalid explicit depth
fn case_69()->bool {
    
    let actual=observe_limits(33024,0,0,0,1);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000081000000000000000001000000000000000100000000000000000001000000000001000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 70: invalid site limit
fn case_70()->bool {
    
    let actual=observe_limits(268500992,0,0,0,0);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000110000000000000000100000000000000000001000000000001000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 71: invalid declaration limit
fn case_71()->bool {
    
    let actual=observe_limits(17596481011712,0,0,0,0);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000001000000000000011000000000000000000001000000000001000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 72: invalid identifier budget
fn case_72()->bool {
    
    let actual=observe_limits(288511851128422400,0,0,0,0);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000001000000000000000100000000000000000001000000000104000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 73: invalid token budget
fn case_73()->bool {
    
    let actual=observe_limits(0,281479271677952,0,0,0);
    let expected=words_from_hex(in "00000200000000000100010000000000400000000000000030000000000000000001000000000000000100000000000000000001000000000001000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 74: hard work bound
fn case_74()->bool {
    
    let actual=observe_limits(0,0,0,134217729,134217729);
    let expected=words_from_hex(in "00000200000000000040000000000000400000000000000030000000000000000001000000000000000100000000000000000001000000000001000000000000010000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 75: all hard maxima admitted with same-source work
fn case_75()->bool {
    
    let actual=observe_limits(288247968606224512,281475110928384,131072,134217728,134217727);
    let expected=words_from_hex(in "00000200000000000000010000000000800000000000000080000000000000000010000000000000001000000000000000000008000000000004000000000000000000000000000001000000000000000100000000000000");
    same_words(in actual,in expected)
}

// case 76: preserve selected kind/start/context words
fn case_76()->bool {
    let raw=words_from_hex(in "0400000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000000c000000000000000400000000000000000000000000000000000000000000000600000000000000000000000000000004000000000000000700000000000000000000000000000020000000000000000a00000000000000000000000000000021000000000000000b00000000000000000000000000000046000000000000000c000000000000000000000000000000");
    let actual=observe_range(in raw.as_slice(),0,5,22);
    let expected=words_from_hex(in "06000000000000000400000000000000000000000000000000000003000000000000000000000000030000000000000000000000000000000c0000000000000004000000000000000000000000000000000000000000000006000000000000000000000000000000040000000000000007000000000000000000000000000000460000000000000016000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 77: empty range
fn case_77()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let actual=observe_range(in raw.as_slice(),1,1,4);
    let expected=words_from_hex(in "0100000000000000460000000000000004000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 78: reversed range
fn case_78()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let actual=observe_range(in raw.as_slice(),4,1,9);
    let expected=words_from_hex(in "0100000000000000460000000000000009000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 79: range including existing EOF appends explicit EOF
fn case_79()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let actual=observe_range(in raw.as_slice(),2,4,99);
    let expected=words_from_hex(in "0300000000000000040000000000000003000000000000000000000000000000460000000000000006000000000000000000000000000000460000000000000063000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 80: EOF word narrows raw byte offset
fn case_80()->bool {
    let raw=words_from_hex(in "0c0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000040000000000000003000000000000000000000000000000460000000000000006000000000000000000000000000000");
    let actual=observe_range(in raw.as_slice(),0,0,4294967297);
    let expected=words_from_hex(in "0100000000000000460000000000000001000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 81: zero site cap rejects before any field
fn case_81()->bool {
    let req=words_from_hex(in "01000000000000000200000000000000030000000000000004000000000000000500000000000000");
    let actual=observe_sites(0,in req.as_slice(),4);
    let expected=words_from_hex(in "000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 82: exact single row retained before later refusal
fn case_82()->bool {
    let req=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000");
    let actual=observe_sites(1,in req.as_slice(),4);
    let expected=words_from_hex(in "010000000000000000000000000000000100000000000000050000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000");
    same_words(in actual,in expected)
}

// case 83: two sites last owner replaced
fn case_83()->bool {
    let req=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000");
    let actual=observe_sites(2,in req.as_slice(),4);
    let expected=words_from_hex(in "0100000000000000010000000000000000000000000000000a000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000");
    same_words(in actual,in expected)
}

// case 84: two sites current owner matches
fn case_84()->bool {
    let req=words_from_hex(in "0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000");
    let actual=observe_sites(2,in req.as_slice(),9);
    let expected=words_from_hex(in "0100000000000000010000000000000001000000000000000a000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a00000000000000");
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
    42
}

```
