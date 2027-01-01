# Public source contract controls

The first fifteen standalone inputs are taken from the existing
`source_proof.ves` unit-test corpus. The final three extend the public
boundary to nested exclusive reborrowing, a wrong result claim, and a
sink product parameter. A public source checker should distinguish aliased
exclusive loans, invalid two-argument overlap, changed earlier versions,
false refinements, and legitimate sibling or independent-root loans.
These public inputs do not prove the entire compiler-to-graph relation.
For an accepted program, the evaluator and JIT return its specified
integer. To build the same accepted body on the native executable path,
rename only the entry function `main` to `answer`, keeping its contract
and all body text, then add the entry wrapper
`fn main() -> i32 { wrapping_i32(answer()) }`. This is required by the
native executable entry signature rather than by the strong-update logic.

## contract_0

```vesper
fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut x = 0u8; set(inout x, inout x); x }
```

## contract_1

```vesper
fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut x = 0u8; let mut y = 0u8; set(inout x, inout y); y }
```

## contract_2

```vesper
struct Pair { a: u8, b: u8 } fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut p = Pair { a: 3, b: 4 }; set(inout p.a, inout p.a); p.a }
```

## contract_3

```vesper
struct Pair { a: u8, b: u8 } fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut p = Pair { a: 3, b: 4 }; set(inout p.a, inout p.b); p.b }
```

## contract_4

```vesper
fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut xs: [u8; 2] = [3, 4]; set(inout xs[1], inout xs[1]); xs[1] }
```

## contract_5

```vesper
fn set(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = 1; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut xs: [u8; 2] = [3, 4]; set(inout xs[0], inout xs[1]); xs[1] }
```

## contract_6

```vesper
struct Pair { a: u8, b: u8 } fn reset(inout a: Pair ~> { p: Pair | p.a == 1 && p.b == 0 }, inout b: u8 ~> { n: u8 | n == 2 }) { a = Pair { a: 1, b: 0 }; b = 2; } fn main() -> { n: u8 | n == 2 } { let mut p = Pair { a: 3, b: 4 }; reset(inout p, inout p.a); p.a }
```

## contract_7

```vesper
struct Pair { a: u8, b: u8 } fn reset(inout b: u8 ~> { n: u8 | n == 2 }, inout a: Pair ~> { p: Pair | p.a == 1 && p.b == 0 }) { a = Pair { a: 1, b: 0 }; b = 2; } fn main() -> { n: u8 | n == 1 } { let mut p = Pair { a: 3, b: 4 }; reset(inout p.a, inout p); p.a }
```

## contract_8

```vesper
struct Pair { a: u8, b: u8 } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 4 } { let mut p = Pair { a: 3, b: 4 }; change(inout p.a, inout p.b); p.a }
```

## contract_9

```vesper
struct Pair { a: u8, b: u8 } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 4 } { let mut p = Pair { a: 3, b: 4 }; change(inout p.a, inout p.b); p.b }
```

## contract_10

```vesper
struct Pair { a: u8, b: u8 } fn read(in a: u8, inout b: u8 ~> { n: u8 | n == a }) { b = a; } fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(in p.a, inout p.a); p.a }
```

## contract_11

```vesper
struct Pair { a: u8, b: u8 } fn read(in a: u8, inout b: u8 ~> { n: u8 | n == a }) { b = a; } fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(in p.a, inout p.b); p.b }
```

## contract_12

```vesper
fn set(in a: u8, in b: u8, inout outp: u8 ~> { n: u8 | n == a }) { outp = a; } fn main() -> { n: u8 | n == 3 } { let x = 3u8; let mut y = 1u8; set(in x, in x, inout y); y }
```

## contract_13

```vesper
struct Pair { a: u8, b: u8 } fn read(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(inout p.a, { p.a = 7; 1u8 }); p.a }
```

## contract_14

```vesper
struct Pair { a: u8, b: u8 } fn read(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(inout p.a, { p.b = 7; 1u8 }); p.a }
```

## reborrow_nested_swap

```vesper
struct Pair { a: u8, b: u8 } struct Outer { p: Pair, untouched: u8 } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn reborrow(inout p: Pair ~> { n: Pair | n.a == p.b && n.b == p.a }) { change(inout p.a, inout p.b); } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { p: Pair { a: 1, b: 42 }, untouched: 9 }; reborrow(inout x.p); x.p.a }
```

## reborrow_nested_swap_wrong_claim

```vesper
struct Pair { a: u8, b: u8 } struct Outer { p: Pair, untouched: u8 } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn reborrow(inout p: Pair ~> { n: Pair | n.a == p.b && n.b == p.a }) { change(inout p.a, inout p.b); } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { p: Pair { a: 1, b: 42 }, untouched: 9 }; reborrow(inout x.p); x.p.b }
```

## copy_sink_product

```vesper
struct Pair { a: u8, b: u8 } fn value(sink p: Pair) -> { n: u8 | n == p.a } { p.a } fn main() -> { n: u8 | n == 42 } { let p = Pair { a: 42, b: 1 }; value(sink p) }
```
