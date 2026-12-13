//! The pool policy in Vesper (`vesper/src/pool_policy.ves`), behind the same API.
use crate::port::pool_policy as port;

use super::reference::Pick;
pub use port::{IdleAction, seeded_idle, seeded_probe_due};

pub struct Picker {
    base: u64,
    window: port::PickWindow,
}

impl Picker {
    pub fn new() -> Self {
        Self {
            base: 0,
            window: port::pick_window(0),
        }
    }

    pub fn pick(&mut self, ticks: u64, streak: u32) -> Pick {
        const OFFSET_MASK: u64 = u64::BITS as u64 - 1;
        let base = ticks & !OFFSET_MASK;
        if self.base != base {
            self.window = port::pick_window(base);
            self.base = base;
        }
        let tick = 1 << (ticks & OFFSET_MASK);
        Pick {
            injector: self.window.injector & tick != 0,
            lifo: streak < self.window.lifo_limit,
            pinned: self.window.pinned & tick != 0,
        }
    }
}

#[cfg(test)]
pub fn serve_injector_first(ticks: u64) -> bool {
    port::serve_injector_first(ticks)
}

#[cfg(test)]
pub fn lifo_allowed(streak: u32) -> bool {
    port::lifo_allowed(streak)
}

#[cfg(test)]
pub fn pinned_first(ticks: u64) -> bool {
    port::pinned_first(ticks)
}

pub fn steal_extra(len: u64) -> u64 {
    port::steal_extra(len)
}

pub fn victims(start: u64, workers: u64) -> impl Iterator<Item = u64> {
    let order = port::victims(start, workers);
    (order.first..order.end).chain(0..order.first)
}

#[cfg(test)]
pub fn steal_victim(start: u64, k: u64, workers: u64) -> u64 {
    port::steal_victim(start, k, workers)
}
