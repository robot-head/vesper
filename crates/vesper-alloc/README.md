# vesper-alloc (Strata)

The Strata host allocators of manuscript chapter 13 include bounded regions with
checked handles, region collections (`RegionVec`, `RegionString`,
`RegionFlatTable`, `RegionSlotArena`, `RegionTiled2`), `CacheBTree`, `Tiled`,
slabs and virtual arenas. [ARENA.md](ARENA.md), [FLAT.md](FLAT.md) and
[TILED.md](TILED.md) describe the collections.

The monomorphic region and vector bookkeeping is Vesper, in
[`vesper/src/`](vesper/src). `build.rs` links it into every build of the crate;
the `vesper-port` feature is accepted for compatibility and changes nothing.
The Rust in `src/` provides the public API and typed wrappers, the generic
`CacheBTree`, destructors, the atomic remote-free queue and the OS memory shims.

`aspect crate alloc check` builds the crate with and without the feature and
confirms that a deliberately wrong Vesper build (`vesper-port-divergent`) is
caught by the expected test in each Vesper area.

`aspect ci test-allocator` runs the [Vesper Anvil consumer](../../tests/integration/allocator).
It sends operation sequences to the [host adapter](examples/alloc-observe)
and checks the returned payloads, typed errors, lifetime records and allocation
counts. Each request runs in its own process. The adapter links the production
allocator and keeps raw pointers, thread-local counters and generic owners
inside that process.

On Windows, the 2 MiB hint aligns the usable base within a lazily committed
reservation. `AlignedOnly` makes no claim about the physical page size.
Remote frees publish batches to the owner with an atomic compare and swap.
The owner detaches the list and sends empty nodes back to the sending shards.
