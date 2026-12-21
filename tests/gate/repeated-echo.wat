;; Call the same component instance repeatedly. The caller's bump allocator
;; resets once each returned list and all of its strings have been checked.
(component
  (type $echo-type (func (param "xs" (list string)) (result (list string))))
  (import "vesper:program/entry@0.1.0" (instance $entry
    (export "main" (func (type $echo-type)))))

  (core module $arena
    ;; Ten 64 KiB pages hold two 256 KiB payloads plus descriptors.
    (memory (export "memory") 10)
    (global $next (mut i32) (i32.const 0))
    (func (export "reset") (param $offset i32)
      (global.set $next (local.get $offset)))
    (func (export "realloc") (param $old i32) (param $len i32)
          (param $align i32) (param $size i32) (result i32)
      (local $p i32)
      (local.set $p (i32.and
        (i32.add (global.get $next) (i32.sub (local.get $align) (i32.const 1)))
        (i32.sub (i32.const 0) (local.get $align))))
      (global.set $next (i32.add (local.get $p) (local.get $size)))
      (memory.copy (local.get $p) (local.get $old)
        (select (local.get $len) (local.get $size)
          (i32.lt_u (local.get $len) (local.get $size))))
      (local.get $p)))
  (core instance $ram (instantiate $arena))
  (core func $echo (canon lower (func $entry "main")
    (memory (core memory $ram "memory")) (realloc (core func $ram "realloc"))))

  (core module $test
    (import "arena" "memory" (memory 10))
    (import "arena" "reset" (func $reset (param i32)))
    (import "callee" "echo" (func $call (param i32 i32 i32)))
    ;; Three (ptr,len) pairs at 0, 8 and 16. The result descriptor follows.
    (global $input i32 (i32.const 0))
    (global $result i32 (i32.const 24))
    (global $lambda i32 (i32.const 32))
    (global $payload i32 (i32.const 64))
    (global $count i32 (i32.const 3))
    (global $x i32 (i32.const 120))
    (func (export "initialize"))
    (func $equal (param $a i32) (param $b i32)
      (if (i32.ne (local.get $a) (local.get $b)) (then unreachable)))
    (func (export "check") (param $length i32) (param $calls i32)
      (local $ptr i32) (local $bytes i32) (local $i i32)
      (i32.store (global.get $input) (global.get $lambda))
      (i32.store offset=4 (global.get $input) (i32.const 2))
      (i32.store offset=8 (global.get $input) (global.get $payload))
      (i32.store offset=12 (global.get $input) (i32.const 0))
      (i32.store offset=16 (global.get $input) (global.get $payload))
      (i32.store offset=20 (global.get $input) (local.get $length))
      ;; UTF-8 lambda (ce bb), followed by the variable-size ASCII string.
      (i32.store16 (global.get $lambda) (i32.const 0xbbce))
      (memory.fill (global.get $payload) (global.get $x) (local.get $length))
      (loop $again
        (call $reset (i32.add (global.get $payload) (local.get $length)))
        (call $call (global.get $input) (global.get $count) (global.get $result))
        (call $equal (i32.load offset=4 (global.get $result)) (global.get $count))
        (local.set $ptr (i32.load (global.get $result)))
        (call $equal (i32.load offset=4 (local.get $ptr)) (i32.const 2))
        (call $equal (i32.load16_u (i32.load (local.get $ptr))) (i32.const 0xbbce))
        (call $equal (i32.load offset=12 (local.get $ptr)) (i32.const 0))
        (call $equal (i32.load offset=20 (local.get $ptr)) (local.get $length))
        (local.set $bytes (i32.load offset=16 (local.get $ptr)))
        (local.set $i (i32.const 0))
        (loop $byte
          (call $equal (i32.load8_u (i32.add (local.get $bytes) (local.get $i))) (global.get $x))
          (br_if $byte (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (local.get $length))))
        (br_if $again (local.tee $calls (i32.sub (local.get $calls) (i32.const 1)))))))
  (core instance $runner (instantiate $test
    (with "arena" (instance $ram))
    (with "callee" (instance (export "echo" (func $echo))))))
  (func (export "wizer-initialize") (canon lift (core func $runner "initialize")))
  (func (export "check") (param "length" u32) (param "calls" u32)
    (canon lift (core func $runner "check"))))
