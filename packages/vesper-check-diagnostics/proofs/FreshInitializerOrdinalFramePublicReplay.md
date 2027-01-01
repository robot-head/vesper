# Public direct ordinal frame boundary controls

Save each exact standalone input and use the pinned Vesper compiler
from FreshInitializerProof.md. The accepted programs must check with
empty diagnostics, evaluate to 42, return status 42 under JIT and
after native build. The three negative programs must reject by their
specified diagnostic. No generic source, physical owner graph or
full linear runtime correspondence follows from these finite examples.

| Input | Required checker/runtime outcome |
|---|---|
| trio_reborrow | accept; 42 |
| trio_reborrow_sibling | accept; 42 |
| trio_false_sibling | E1599 |
| trio_shared_reborrow | E0307 |
| trio_out_nested | accept; 42 |
| trio_out_scalar | accept; 42 |
| trio_linear_sink | accept; 42 |
| trio_linear_after_move | E0303 |

## trio_reborrow

```vesper
struct Trio { a: u8, b: u8, c: u8 } fn set(inout p: u8 ~> { q: u8 | q == 42 }) { p = 42; } fn relay(inout p: Trio ~> { q: Trio | q.c == 42 && q.a == p.a && q.b == p.b }) { set(inout p.c); } fn result() -> { n: u8 | n == 42 } { let mut p = Trio {a:10,b:11,c:12}; relay(inout p); p.c } fn main()->i32 { wrapping_i32(result()) }
```

## trio_reborrow_sibling

```vesper
struct Trio { a: u8, b: u8, c: u8 } fn set(inout p: u8 ~> { q: u8 | q == 42 }) { p = 42; } fn relay(inout p: Trio ~> { q: Trio | q.c == 42 && q.a == p.a && q.b == p.b }) { set(inout p.c); } fn result() -> { n: u8 | n == 42 } { let mut p = Trio {a:42,b:11,c:12}; relay(inout p); p.a } fn main()->i32 { wrapping_i32(result()) }
```

## trio_false_sibling

```vesper
struct Trio { a: u8, b: u8, c: u8 } fn set(inout p: u8 ~> { q: u8 | q == 42 }) { p = 42; } fn relay(inout p: Trio ~> { q: Trio | q.c == 42 && q.a == p.a && q.b == p.b }) { set(inout p.c); } fn result() -> { n: u8 | n == 99 } { let mut p = Trio {a:42,b:11,c:12}; relay(inout p); p.a } fn main()->i32 { wrapping_i32(result()) }
```

## trio_shared_reborrow

```vesper
struct Trio { a: u8, b: u8, c: u8 } fn set(inout p: u8) { p = 42; } fn relay(in p: Trio) { set(inout p.c); } fn main()->i32 { 42 }
```

## trio_out_nested

```vesper
struct Trio { a: u8, b: u8, c: u8 } fn write(out x: u8) { x = 42; } fn relay(out p: Trio) { p.a = 10; p.b = 11; write(out p.c); } fn main() -> i32 { let mut p: Trio; relay(out p); wrapping_i32(p.c) }
```

## trio_out_scalar

```vesper
fn write(out x: u8) { x = 42; } fn relay(out x: u8) { write(out x); } fn main() -> i32 { let mut x: u8; relay(out x); wrapping_i32(x) }
```

## trio_linear_sink

```vesper
linear struct Trio { a: u8, b: u8, c: u8 } fn consume(sink x: Trio) -> u8 { let Trio { a, b, c } = x; if a == 10 && b == 11 { c } else { 0u8 } } fn relay(sink t: Trio) -> u8 { consume(sink t) } fn main() -> i32 { let t = Trio {a:10,b:11,c:42}; wrapping_i32(relay(sink t)) }
```

## trio_linear_after_move

```vesper
linear struct Trio { a: u8, b: u8, c: u8 } fn consume(sink x: Trio) -> u8 { let Trio { a, b, c } = x; if a == 10 && b == 11 { c } else { 0u8 } } fn main() -> i32 { let t = Trio {a:10,b:11,c:42}; let n = consume(sink t); wrapping_i32(n +% consume(sink t)) }
```
