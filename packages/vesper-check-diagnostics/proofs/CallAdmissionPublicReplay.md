# Public multi-argument source controls

These standalone Vesper source inputs exercise nested product and fixed-array
ordinal writes, repeated shared loans alongside a mutation, a computed
shared argument, and two late duplicate mutable-place cases. A valid
disjoint call must preserve the specified values and return 42. A compiler
generic decline on the duplicate case must not be reported as a precise
diagnostic or proof. For an accepted refined-return source body, check and
execute the original unchanged on evaluator/JIT; for native executable,
rename only `main` to `answer`, keeping the contract and body, and append
`fn main() -> i32 { wrapping_i32(answer()) }`.

## three_nested_disjoint

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn write3(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }, inout c: u8 ~> { n: u8 | n == 3 }) { a = 1; b = 2; c = 3; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; write3(inout x.left.a, inout x.left.b, inout x.right.a); if x.left.a == 1 && x.left.b == 2 && x.right.a == 3 && x.right.b == 6 { 42u8 } else { 0u8 } }
```

## three_late_duplicate_first

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn write3(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }, inout c: u8 ~> { n: u8 | n == 3 }) { a = 1; b = 2; c = 3; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; write3(inout x.left.a, inout x.left.b, inout x.left.a); 42u8 }
```

## three_late_duplicate_middle

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn write3(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }, inout c: u8 ~> { n: u8 | n == 3 }) { a = 1; b = 2; c = 3; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; write3(inout x.left.a, inout x.left.b, inout x.left.b); 42u8 }
```

## three_array_ordinals

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn write3(inout a: u8 ~> { n: u8 | n == 1 }, inout b: u8 ~> { n: u8 | n == 2 }, inout c: u8 ~> { n: u8 | n == 3 }) { a = 1; b = 2; c = 3; } fn main() -> { n: u8 | n == 42 } { let mut xs: [u8; 4] = [3,4,5,6]; write3(inout xs[0], inout xs[1], inout xs[2]); if xs[0] == 1 && xs[1] == 2 && xs[2] == 3 && xs[3] == 6 { 42u8 } else { 0u8 } }
```

## three_shared_and_mutable

```vesper
struct Pair { a: u8, b: u8 } fn use3(in a: u8, in b: u8, inout c: u8 ~> { n: u8 | n == a }) { c = a; } fn main() -> { n: u8 | n == 42 } { let mut x = Pair { a: 42, b: 3 }; use3(in x.a, in x.a, inout x.b); x.b }
```

## three_computed_shared

```vesper
struct Pair { a: u8, b: u8 } fn use3(inout a: u8 ~> { n: u8 | n == c }, in b: u8, inout c: u8 ~> { n: u8 | n == a }) { let t = a; a = c; c = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Pair { a: 1, b: 42 }; use3(inout x.a, 7u8, inout x.b); x.a }
```
