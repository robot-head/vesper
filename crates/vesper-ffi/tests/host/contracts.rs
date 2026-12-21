// The grouped and individual Cargo targets share the exact same observations.
pub mod sample;

#[path = "cases/sys_callbacks.rs"]
mod sys_callbacks;
#[path = "cases/sys_cstr_list.rs"]
mod sys_cstr_list;
#[path = "cases/sys_floats.rs"]
mod sys_floats;
#[path = "cases/sys_pointers.rs"]
mod sys_pointers;
#[path = "cases/sys_slices.rs"]
mod sys_slices;
#[path = "cases/sys_variadic.rs"]
mod sys_variadic;
