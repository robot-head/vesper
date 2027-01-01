# Public source modular reborrow and sink/out controls

Check the exact standalone inputs. For accepted refined-return entry bodies,
use the exact original for check/evaluator/JIT; for native executable only,
rename main to answer and append `fn main() -> i32 { wrapping_i32(answer()) }`.
Accepted cases return 42; a generic unsupported result on the duplicate
case is not a semantic diagnostic, and the moved-place negative must
not be accepted. These controls do not prove the callee-body or actual
physical representation relation.

## reborrow_disjoint_nested

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn inner(inout a: u8 ~> { n: u8 | n == 42 }, inout b: u8 ~> { n: u8 | n == 7 }) { a = 42; b = 7; } fn relay(inout a: u8 ~> { n: u8 | n == 42 }, inout b: u8 ~> { n: u8 | n == 7 }) { inner(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; relay(inout p.left.a, inout p.left.b); if p.left.b == 7 && p.right.a == 5 && p.right.b == 6 { p.left.a } else { 0u8 } }
```

## reborrow_distinct_roots

```vesper
fn inner(inout a: u8 ~> { n: u8 | n == 42 }, inout b: u8 ~> { n: u8 | n == 5 }) { a = 42; b = 5; } fn relay(inout a: u8 ~> { n: u8 | n == 42 }, inout b: u8 ~> { n: u8 | n == 5 }) { inner(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut a = 1u8; let mut b = 2u8; relay(inout a, inout b); if b == 5 { a } else { 0u8 } }
```

## reborrow_duplicate

```vesper
fn inner(inout a: u8 ~> { n: u8 | n == 42 }, inout b: u8 ~> { n: u8 | n == 5 }) { a = 42; b = 5; } fn relay(inout a: u8 ~> { n: u8 | n == 42 }) { inner(inout a, inout a); } fn main() -> { n: u8 | n == 42 } { let mut a = 1u8; relay(inout a); a }
```

## borrowed_old_relation

```vesper
struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }
```

## reborrow_shared_inout

```vesper
struct Pair { a: u8, b: u8 } fn inner(in a: u8, inout b: u8 ~> { n: u8 | n == a }) { b = a; } fn relay(in a: u8, inout b: u8 ~> { n: u8 | n == a }) { inner(in a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 42, b: 3 }; relay(in p.a, inout p.b); p.b }
```

## ordinary_copy_sink

```vesper
fn eat(sink x: u8) -> { n: u8 | n == x } { x } fn relay(sink x: u8) -> { n: u8 | n == x } { eat(x) } fn main() -> { n: u8 | n == 42 } { relay(42u8) }
```

## output_summary

```vesper
fn write(out x: u8) { x = 42; } fn main() -> i32 { let mut x: u8; write(out x); wrapping_i32(x) }
```

## linear_sink_replay

```vesper
linear struct Token { value: u8 } fn consume(sink x: Token) -> u8 { let Token { value } = x; value } fn relay(sink t: Token) -> u8 { consume(sink t) } fn main() -> i32 { let t = Token { value: 42 }; wrapping_i32(relay(sink t)) }
```

## linear_sink_after_move

```vesper
linear struct Token { value: u8 } fn consume(sink x: Token) -> u8 { let Token { value } = x; value } fn main() -> i32 { let t = Token { value: 42 }; let a = consume(sink t); wrapping_i32(a +% consume(sink t)) }
```
