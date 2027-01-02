# Public nested exchange and copy-occurrence controls

These are exact standalone public Vesper programs. The correct disjoint
nested exchanges, including equal-valued copy products, should preserve
the specified leaves. The one-sided write after equal-copy exchange
must not change the other occurrence; its corresponding false contract
must be rejected. A borrowed non-copy product cannot be moved through
a borrowed parameter by a hand-written swap. The builtin in-place swap
and later-argument controls exercise separate public language paths;
a generic compiler decline is not a precise checker rejection or proof.
For a successfully checked body with refined u8 result, use the original
body unchanged on evaluator/JIT; for native executable entry rename
`main` to `answer` and append
`fn main() -> i32 { wrapping_i32(answer()) }`.

## nested_cross_parent

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left.a, inout x.right.b); if x.left.a == 6 && x.left.b == 4 && x.right.a == 5 && x.right.b == 3 { 42u8 } else { 0u8 } }
```

## nested_same_parent

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left.a, inout x.left.b); if x.left.a == 4 && x.left.b == 3 && x.right.a == 5 && x.right.b == 6 { 42u8 } else { 0u8 } }
```

## nested_duplicate_values

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 3, b: 4 } }; change(inout x.left.a, inout x.right.b); if x.left.a == 4 && x.left.b == 4 && x.right.a == 3 && x.right.b == 3 { 42u8 } else { 0u8 } }
```

## nested_wrong_sibling_claim

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left.a, inout x.right.b); if x.left.a == 6 && x.left.b == 3 && x.right.a == 5 && x.right.b == 3 { 42u8 } else { 0u8 } }
```

## nested_duplicate_place

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left.a, inout x.left.a); 42u8 }
```

## nested_whole_product

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: Pair ~> { n: Pair | n.a == b.a && n.b == b.b }, inout b: Pair ~> { n: Pair | n.a == a.a && n.b == a.b }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left, inout x.right); if x.left.a == 5 && x.left.b == 6 && x.right.a == 3 && x.right.b == 4 { 42u8 } else { 0u8 } }
```

## nested_later_sibling

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn keep(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 42, b: 4 }, right: Pair { a: 5, b: 6 } }; keep(inout x.left.a, { x.left.b = 7; 1u8 }); x.left.a }
```

## nested_later_target

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn keep(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 42, b: 4 }, right: Pair { a: 5, b: 6 } }; keep(inout x.left.a, { x.left.a = 7; 1u8 }); x.left.a }
```

## nested_copy_whole_product

```vesper
copy struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: Pair ~> { n: Pair | n.a == b.a && n.b == b.b }, inout b: Pair ~> { n: Pair | n.a == a.a && n.b == a.b }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left, inout x.right); if x.left.a == 5 && x.left.b == 6 && x.right.a == 3 && x.right.b == 4 { 42u8 } else { 0u8 } }
```

## nested_builtin_whole_product

```vesper
struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: Pair ~> { n: Pair | n.a == b.a && n.b == b.b }, inout b: Pair ~> { n: Pair | n.a == a.a && n.b == a.b }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 5, b: 6 } }; change(inout x.left, inout x.right); if x.left.a == 5 && x.left.b == 6 && x.right.a == 3 && x.right.b == 4 { 42u8 } else { 0u8 } }
```

## equal_copy_exchange_then_write

```vesper
copy struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: Pair ~> { n: Pair | n.a == b.a && n.b == b.b }, inout b: Pair ~> { n: Pair | n.a == a.a && n.b == a.b }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 3, b: 4 } }; change(inout x.left, inout x.right); x.left.a = 9; if x.left.a == 9 && x.left.b == 4 && x.right.a == 3 && x.right.b == 4 { 42u8 } else { 0u8 } }
```

## equal_copy_exchange_then_write_wrong_claim

```vesper
copy struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn change(inout a: Pair ~> { n: Pair | n.a == b.a && n.b == b.b }, inout b: Pair ~> { n: Pair | n.a == a.a && n.b == a.b }) { let t = a; a = b; b = t; } fn main() -> { n: u8 | n == 42 } { let mut x = Outer { left: Pair { a: 3, b: 4 }, right: Pair { a: 3, b: 4 } }; change(inout x.left, inout x.right); x.left.a = 9; if x.left.a == 9 && x.left.b == 4 && x.right.a == 9 && x.right.b == 4 { 42u8 } else { 0u8 } }
```
