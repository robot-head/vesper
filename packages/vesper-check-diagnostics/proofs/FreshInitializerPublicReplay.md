# Public initializer boundary controls

Save each Vesper block separately. Supported named/mixed-width ordinary
products, old-product update, and sink controls should check and return 42
through evaluator, JIT and native. False initial-field refinement must
refuse E1599. Equal-copy occurrence and mixed-mode cases record the pinned
compiler's unsupported boundary, not a successful source proof. Numerical
tuple-field spelling is a syntax refusal, not a semantic negative.

## 0: named_nested_binary

Expected: check and return 42.

```vesper
struct Pair { a: u8, b: u8 } struct Outer { p: Pair, flag: bool } fn read(in x: Outer) -> { n: u8 | n == x.p.a } { x.p.a } fn main() -> { n: u8 | n == 42 } { let p = Outer { p: Pair { a: 42, b: 3 }, flag: true }; read(in p) }
```

## 1: tuple_nested_binary

Expected: syntax refusal E0002.

```vesper
fn read(in x: ((u8,u8),bool)) -> { n: u8 | n == 42 } { if x.1 { 42u8 } else { 42u8 } } fn main() -> { n: u8 | n == 42 } { read(in ((1u8,2u8),true)) }
```

## 2: fixed_mixed_widths

Expected: check and return 42.

```vesper
struct Pair { a: u8, b: u16 } fn read(in x: Pair) -> { n: u8 | n == x.a } { x.a } fn main() -> { n: u8 | n == 42 } { read(in Pair { a: 42, b: 1000 }) }
```

## 3: copy_equal_occurrences

Expected: unsupported by pinned compiler.

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn read(in x: Outer) -> { n: u8 | n == x.right.a } { x.right.a } fn main() -> { n: u8 | n == 42 } { let p = Pair { a: 42, b: 1 }; read(in Outer { left: p, right: p }) }
```

## 4: multiple_modes

Expected: unsupported by pinned compiler.

```vesper
struct Pair { a: u8, b: u8 } fn update(in a: Pair, inout b: u8 ~> { n: u8 | n == a.a }, sink c: Pair) { b = a.a; } fn main() -> { n: u8 | n == 42 } { let p = Pair { a: 42, b: 1 }; let mut b = 0u8; update(in p, inout b, sink p); b }
```

## 5: initial_old_product

Expected: check and return 42.

```vesper
struct Pair { a: u8, b: u8 } fn swap(inout p: Pair ~> { q: Pair | q.a == p.b && q.b == p.a }) { let t = p.a; p.a = p.b; p.b = t; } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 1, b: 42 }; swap(inout p); p.a }
```

## 6: false_initial_field_claim

Expected: refuse E1599.

```vesper
struct Pair { a: u8, b: u8 } fn read(in p: Pair) -> { n: u8 | n == p.b } { p.a } fn main() -> { n: u8 | n == 42 } { read(in Pair { a: 42, b: 1 }) }
```

## 7: copy_sink_product

Expected: check and return 42.

```vesper
struct Pair { a: u8, b: u8 } fn read(sink p: Pair) -> { n: u8 | n == p.a } { p.a } fn main() -> { n: u8 | n == 42 } { read(sink Pair { a:42,b:1 }) }
```

## 8: linear_sink_shape_boundary

Expected: check and return 42.

```vesper
linear struct Token { value: u8 } fn consume(sink t: Token) -> u8 { let Token { value } = t; value } fn main() -> i32 { wrapping_i32(consume(sink Token {value:42})) }
```
