# Public ordinary ordinal product controls

Each block is a separate source. The first four are expected to check and
return 42 through evaluator, JIT and native execution. The final incorrect
third-field refinement must refuse E1599. Native entry wrappers preserve
the refined functions while providing a plain i32 main.

## 0: unary_named

```vesper
struct One { item: u8 } fn read(in p: One) -> { n: u8 | n == p.item } { p.item } fn result() -> { n: u8 | n == 42 } { read(in One {item:42}) } fn main()->i32 { wrapping_i32(result()) }
```

## 1: trio_third

```vesper
struct Trio { a: u8, b: u16, c: u8 } fn read(in p: Trio) -> { n: u8 | n == p.c } { p.c } fn result() -> { n: u8 | n == 42 } { read(in Trio {a:1,b:900,c:42}) } fn main()->i32 { wrapping_i32(result()) }
```

## 2: trio_old_swap

```vesper
struct Trio { a: u8, b: u16, c: u8 } fn swap(inout p: Trio ~> { q: Trio | q.a == p.c && q.c == p.a && q.b == p.b }) { let t = p.a; p.a = p.c; p.c = t; } fn result() -> { n: u8 | n == 42 } { let mut p = Trio {a:1,b:900,c:42}; swap(inout p); p.a } fn main()->i32 { wrapping_i32(result()) }
```

## 3: nested_trio

```vesper
struct Trio { a: u8, b: u16, c: u8 } struct Outer { x: bool, y: Trio, z: bool } fn read(in p: Outer) -> { n: u8 | n == p.y.c } { p.y.c } fn result() -> { n: u8 | n == 42 } { read(in Outer {x:true,y:Trio {a:1,b:900,c:42},z:false}) } fn main()->i32 { wrapping_i32(result()) }
```

## 4: false_third_claim

```vesper
struct Trio { a: u8, b: u16, c: u8 } fn read(in p: Trio) -> { n: u8 | n == p.c } { p.a } fn main() -> { n: u8 | n == 42 } { read(in Trio {a:42,b:900,c:1}) }
```
