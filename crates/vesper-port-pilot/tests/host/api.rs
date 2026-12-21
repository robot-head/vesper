//! Observe the public API through the default and port-backed crates.
mod verdict;
use verdict::observe;
use vesper_port_pilot::*;

observe!(reports_its_implementation, trace, {
    trace.push(IMPLEMENTATION);
});

observe!(gcd_matches_euclid, trace, {
    trace.push(gcd(0, 0));
    trace.push(gcd(12, 18));
    trace.push(gcd(17, 5));
    trace.push(gcd(u64::MAX, 3));
    trace.push(gcd(1 << 40, 1 << 20));
});

observe!(clamp_and_bounds, trace, {
    trace.push(clamp(5, 0, 10));
    trace.push(clamp(-5, 0, 10));
    trace.push(clamp(50, 0, 10));
    trace.push(clamp(i64::MIN, i64::MIN, i64::MAX));
    trace.push(bounds(3, -4));
    trace.push(bounds(i64::MAX, i64::MIN));
});

observe!(structs_cross_the_boundary, trace, {
    trace.push(midpoint(Point { x: 2, y: -8 }, Point { x: 10, y: 3 }));
    trace.push(midpoint(
        Point { x: i64::MAX, y: 0 },
        Point { x: i64::MAX, y: 0 },
    ));
});

observe!(enums_cross_the_boundary, trace, {
    trace.push(area(Shape::Empty));
    trace.push(area(Shape::Square(-7)));
    trace.push(area(Shape::Rect { w: 3, h: 5 }));
    trace.push(area(Shape::Square(1 << 32)));
});

observe!(several_fail_types_map_to_one_error_enum, trace, {
    trace.push(ratio(7, 2));
    trace.push(ratio(-7, 2));
    trace.push(ratio(1, 0));
    trace.push(ratio(i64::MIN, -1));
});

observe!(narrow_integer_kinds, trace, {
    trace.push(add_i8(-100, -28));
    trace.push(add_i8(-100, -29));
    trace.push(add_i8(100, 27));
    trace.push(add_i8(-1, -1));
    trace.push(sum_u16(65_000, 535));
    trace.push(sum_u16(65_000, 536));
});

observe!(options_cross_the_boundary, trace, {
    trace.push(first_some(Some(1), Some(2)));
    trace.push(first_some(None, Some(u32::MAX)));
    trace.push(first_some(None, None));
});

observe!(recursion_and_checked_arithmetic, trace, {
    trace.push(collatz_steps(1));
    trace.push(collatz_steps(27));
    trace.push(collatz_steps(u64::MAX));
});

observe!(bytes_and_booleans, trace, {
    for byte in u8::MIN..=u8::MAX {
        trace.push(is_digit(byte));
    }
});
