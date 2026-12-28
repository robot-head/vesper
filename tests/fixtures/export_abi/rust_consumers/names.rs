//! Calls every export of `../libraries/names.ves` through its Rust binding.
mod names;

fn main() {
    assert_eq!(names::swap_pair((3, 4)), (4, 3));
    assert_eq!(names::scalar_names(1, 2, 3), 123);
    assert_eq!(names::prefixed_name(1, (2, 3)), 123);
    assert_eq!(names::checked_names(2, 3), Ok(5));
}
