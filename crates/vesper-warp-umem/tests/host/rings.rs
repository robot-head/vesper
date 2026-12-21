//! SPSC ring semantics: power-of-two sizes, cached indices, u32 wrap-around,
//! all-or-nothing reserve, partial peek, and window checks.

pub mod observations;

use vesper_warp_umem::{ConsumerRing, ProducerRing, Ring, RingError, pop_one, push_one};

#[test]
fn rejects_non_power_of_two_sizes() {
    crate::observations::collect("rings/rejects_non_power_of_two_sizes", || {
        for size in [0, 3, 6, 100] {
            crate::observations::pair(
                "invalid length",
                &(Ring::<u64>::new(size).unwrap_err()),
                &RingError::InvalidSize,
            );
        }
        crate::observations::sample("single entry", &(Ring::<u64>::new(1).is_ok()));
        crate::observations::sample("capacity", &(Ring::<u64>::new(16).unwrap().capacity()));
    })
}

#[test]
fn reserve_is_all_or_nothing_and_peek_is_partial() {
    crate::observations::collect(
        "rings/reserve_is_all_or_nothing_and_peek_is_partial",
        || {
            let mut ring = Ring::<u64>::new(8).unwrap();
            let idx = ProducerRing::reserve(&mut ring, 5).unwrap();
            for i in 0..5 {
                ring.write(idx.wrapping_add(i), u64::from(i) * 10).unwrap();
            }
            ProducerRing::submit(&mut ring, 5).unwrap();
            crate::observations::sample("reservation", &ProducerRing::reserve(&mut ring, 4));
            let idx = ProducerRing::reserve(&mut ring, 3).unwrap();
            ProducerRing::unreserve(&mut ring, 3).unwrap();
            crate::observations::sample("committed count", &ring.len());
            let _ = idx;

            let (n, first) = ring.peek(2);
            crate::observations::sample("first window", &n);
            crate::observations::sample("first value", &ring.read(first).unwrap());
            crate::observations::sample("second value", &ring.read(first.wrapping_add(1)).unwrap());
            crate::observations::sample("past window", &ring.read(first.wrapping_add(2)));
            ConsumerRing::release(&mut ring, 2).unwrap();
            // Peek returns what remains of the cached batch first, then refreshes.
            let (n, _) = ring.peek(10);
            crate::observations::sample("short read", &n);
            ConsumerRing::unpeek(&mut ring, 3).unwrap();
            let (n, first) = ring.peek(10);
            crate::observations::sample("restored window", &n);
            crate::observations::sample("next value", &ring.read(first).unwrap());
            ConsumerRing::release(&mut ring, 3).unwrap();
            crate::observations::sample("drained", &ring.is_empty());
        },
    )
}

#[test]
fn window_errors_are_typed() {
    crate::observations::collect("rings/window_errors_are_typed", || {
        let mut ring = Ring::<u64>::new(4).unwrap();
        crate::observations::sample("unreserved write", &ring.write(0, 1));
        let idx = ProducerRing::reserve(&mut ring, 2).unwrap();
        crate::observations::pair(
            "excess submit",
            &ProducerRing::submit(&mut ring, 3),
            &Err(RingError::CountExceedsWindow {
                requested: 3,
                outstanding: 2,
            }),
        );
        ring.write(idx, 1).unwrap();
        // Partial submit publishes the first reserved slot only.
        ProducerRing::submit(&mut ring, 1).unwrap();
        crate::observations::sample("visible count", &ring.len());
        ring.write(idx.wrapping_add(1), 2).unwrap();
        ProducerRing::submit(&mut ring, 1).unwrap();
        crate::observations::sample("visible entries", &(ring.committed().collect::<Vec<_>>()));
        crate::observations::pair(
            "excess release",
            &ConsumerRing::release(&mut ring, 1),
            &Err(RingError::CountExceedsWindow {
                requested: 1,
                outstanding: 0,
            }),
        );
    })
}

#[test]
fn indices_wrap_modulo_two_to_the_32() {
    crate::observations::collect("rings/indices_wrap_modulo_two_to_the_32", || {
        for start in [u32::MAX - 2, u32::MAX, 0x8000_0000 - 1] {
            let mut ring = Ring::<u64>::with_initial_index(4, start).unwrap();
            let mut next = 0u64;
            let mut expect = 0u64;
            for round in 0..50u64 {
                let burst = (round % 4) + 1;
                for _ in 0..burst {
                    if push_one(&mut ring, next) {
                        next += 1;
                    }
                }
                crate::observations::ordering("occupancy", &ring.len(), &4);
                for _ in 0..(round % 3) + 1 {
                    if let Some(v) = pop_one(&mut ring) {
                        crate::observations::pair("wrapped delivery", &v, &expect);
                        expect += 1;
                    }
                }
            }
            while let Some(v) = pop_one(&mut ring) {
                crate::observations::pair("final delivery", &v, &expect);
                expect += 1;
            }
            crate::observations::pair("total advanced", &expect, &next);
            crate::observations::pair("producer progress", &ring.producer_index(), &start);
        }
    })
}

#[test]
fn producer_cache_refreshes_only_when_short() {
    crate::observations::collect("rings/producer_cache_refreshes_only_when_short", || {
        let mut ring = Ring::<u64>::new(4).unwrap();
        crate::observations::sample("initial free", &ProducerRing::free_entries(&mut ring, 4));
        for v in 0..4 {
            crate::observations::sample("push", &push_one(&mut ring, v));
        }
        crate::observations::sample("free when full", &ProducerRing::free_entries(&mut ring, 1));
        crate::observations::sample("pop", &pop_one(&mut ring));
        // A cached view saying "0 free" is refreshed from the shared consumer.
        crate::observations::sample("refreshed free", &ProducerRing::free_entries(&mut ring, 1));
        crate::observations::sample("fill last", &push_one(&mut ring, 4));
        crate::observations::sample("overfill", &push_one(&mut ring, 5));
    })
}
