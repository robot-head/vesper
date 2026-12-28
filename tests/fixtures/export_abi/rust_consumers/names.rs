//! Calls every export of `../libraries/names.ves` through its Rust binding.
mod names;

fn main() {
    assert_eq!(names::swap_pair((3, 4)), (4, 3));
    assert_eq!(names::scalar_names(1, 2, 3), 123);
    assert_eq!(names::prefixed_name(1, (2, 3)), 123);
    assert_eq!(names::checked_names(2, 3), Ok(5));
    assert_eq!(names::keep_abi(names::Abi { a: 7 }), names::Abi { a: 7 });
    assert_eq!(names::bytes_of(names::Vec::Byte(9)), std::vec![9u8]);
    assert_eq!(names::crate_(11), 11);
    let ten = (9, 1, 2, true, 3, 4, 5, (-6, 7, 8));
    assert_eq!(names::ten(9), ten);
    assert_eq!(names::ten_sum(ten), 41);
    assert_eq!(names::ten_owned(5), (std::vec![5u8], 1, 2, 3, 4, 5, 6, (7, 8)));
}
