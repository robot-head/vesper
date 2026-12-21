//! Host observations for the allocator Anvil consumers. The Vesper caller
//! supplies a single space-delimited request and checks the resulting data.
//! Running one request per process keeps allocator instrumentation isolated.

mod backing;
mod counts;
mod flat_core;
mod flat_layout;
mod flat_model;
mod flat_region;
mod keys;
mod records;
mod references;
mod region_model;
mod regions;
mod shards;
mod slabs;
mod slot_events;
mod slots;
mod strings;
mod tile_layout;
mod tile_regions;
mod tile_rows;
mod traces;
mod trees;
mod values;
mod vectors;
mod virtuals;

use std::str::SplitAsciiWhitespace;

struct Request<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Request<'a> {
    fn word(&mut self) -> &'a str {
        self.0.next().expect("missing request field")
    }
    fn size(&mut self) -> usize {
        match self.word() {
            "max" => usize::MAX,
            "signed-max" => isize::MAX as usize,
            "past-signed" => isize::MAX as usize + 1,
            "past-u32" => u32::MAX as usize + 1,
            value => value.parse().expect("invalid size"),
        }
    }
}

fn main() {
    let input = std::env::args().nth(1).expect("missing observation");
    let mut request = Request(input.split_ascii_whitespace());
    match request.0.next() {
        Some("implementation") => println!("{}", vesper_alloc::IMPLEMENTATION),
        Some("count") => counts::observe(&mut request),
        Some("flat") => flat_core::observe(&mut request),
        Some("flat-layout") => flat_layout::observe(&mut request),
        Some("flat-model") => flat_model::observe(&mut request),
        Some("flat-region") => flat_region::observe(&mut request),
        Some("keys") => keys::observe(&mut request),
        Some("records") => records::observe(&mut request),
        Some("tile-layout") => tile_layout::observe(&mut request),
        Some("tile-region") => tile_regions::observe(&mut request),
        Some("tile-rows") => tile_rows::observe(&mut request),
        Some("refs") => references::observe(&mut request),
        Some("region") => regions::observe(&mut request),
        Some("model") => region_model::observe(&mut request),
        Some("values") => values::observe(&mut request),
        Some("vector") => vectors::observe(&mut request),
        Some("virtual") => virtuals::observe(&mut request),
        Some("string") => strings::observe(&mut request),
        Some("trace") => traces::observe(&mut request),
        Some("shard") => shards::observe(&mut request),
        Some("slab") => slabs::observe(&mut request),
        Some("slot-events") => slot_events::observe(&mut request),
        Some("slots") => slots::observe(&mut request),
        Some("tree") => trees::observe(&mut request),
        _ => panic!("unknown observation"),
    }
    if request.0.next().is_some() {
        panic!("unexpected trailing field");
    }
}
