//! Send raw callback addresses and call results. Only Rust can observe TypeId.
#![cfg(feature = "vesper-port")]
mod verdict;
use verdict::observe;
use vesper_port_pilot::fnptrs::{self, repr};

observe!(
    a_table_of_pointers_comes_back_and_is_called_through,
    trace,
    {
        let t = fnptrs::open(3).unwrap();
        let lent = repr::Table::from_value(&t);
        trace.push(t.add.addr());
        trace.push(t.mul.addr());
        trace.push(t.scale);
        // SAFETY: both handles originate from open and remain unchanged.
        trace.push(unsafe { fnptrs::combine(&lent, 4, 5) });
        let back = lent.to_value();
        trace.push(back.add.addr());
        trace.push(back.mul.addr());
        trace.push(back.scale);
    }
);

observe!(single_pointers_cross_both_ways, trace, {
    let t = fnptrs::open(3).unwrap();
    let lent = repr::Table::from_value(&t);
    trace.push(t.add.addr());
    trace.push(t.mul.addr());
    // SAFETY: every pointer comes from open or pick, unchanged.
    unsafe {
        let mul = fnptrs::pick(&lent, true);
        let add = fnptrs::pick(&lent, false);
        trace.push(mul.addr());
        trace.push(add.addr());
        trace.push(fnptrs::call(mul, 6, 7));
        trace.push(fnptrs::call(add, 6, 7));
    }
    trace.push(fnptrs::missing());
});

observe!(an_inout_table_is_rewritten_in_place, trace, {
    let t = fnptrs::open(3).unwrap();
    let mut lent = repr::Table::from_value(&t);
    trace.push(t.add.addr());
    trace.push(t.mul.addr());
    // SAFETY: swap exchanges two pointers from open.
    unsafe {
        fnptrs::swap(&mut lent);
        trace.push(lent.add.addr());
        trace.push(lent.mul.addr());
        trace.push(fnptrs::combine(&lent, 4, 5));
    }
});

observe!(another_callback_type_is_another_rust_type, trace, {
    trace.push(core::any::TypeId::of::<vesper_port_abi::FnPtr<0>>());
    trace.push(core::any::TypeId::of::<vesper_port_abi::FnPtr<1>>());
    let d = fnptrs::double().unwrap();
    // SAFETY: d came from double, unchanged.
    trace.push(unsafe { fnptrs::call_unary(d, 21) });
});
