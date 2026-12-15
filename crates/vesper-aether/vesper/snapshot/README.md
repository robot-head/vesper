# Snapshot metadata and fault addresses

`@vesper/aether-snapshot` checks 4 KiB guest page metadata before the
caller clones page vectors or reads any content. All ranges use an
exclusive end that must fit in `u64`.

## Validation order

1. Pass the slot count, requested limits and application ceilings to
   `snapshot_limits`. Reject any error before allocating slot storage.
2. Start with zero total bytes. For each input slot call `snapshot_slot`
   and use the returned total for the next slot. A private slot has
   `shared = Option::None`. A shared read-only slot records the entire
   object ID, object length and starting offset.
3. Before advancing to the next slot, feed all its mappings to
   `snapshot_pages` in contiguous, nonoverlapping batches. The first
   index is zero. The final batch must end at the slot's page count.
   A shared page must name the **same artifact blob**, length and
   exact expected offset. A private page is either zero or copy-on-write.
4. Call `snapshot_overlaps` once with those checked slots in the same
   order. Within one VM, IDs must be unique and guest ranges disjoint.
   Host ranges may coincide only for identical shared read-only spans.
   Adjacent ranges may touch. On success the caller can retain the
   immutable map for resolution.

For repeated lookups, keep one immutable row per validated slot in
input order. Each row has four `u64` words holding the VM ID, slot ID,
guest start and exclusive guest end. `snapshot_locate` takes this table
and a VM ID. With `SnapshotQuery::SlotId` it returns the slot index and
the first page. With `SnapshotQuery::Fault` it returns the slot index,
page index and aligned guest address for a byte address. A missing VM,
hole, exclusive end or partial row returns `None`.

Use `snapshot_gpa` to convert a page index to an address within a
validated slot. It rejects the exclusive end and reports multiplication
and addition overflow. `snapshot_end` checks standalone ranges.

## Rust adapter and tests

The Cargo `vesper-port` adapter converts metadata in batches of up to
256 pages. It builds the lookup table once, using 32 bytes per slot.
The Rust host owns the page vectors and performs verified
CAS file access. The reference implementation remains the default.

```
vesper test crates/vesper-aether/vesper/snapshot
cargo +1.100.0 test --locked -p vesper-aether --features vesper-port --lib snapshot_port::
cargo +1.100.0 test --locked -p vesper-aether --features vesper-port --test snapshot --test hotset_store
bazel test --config=stage2-ports //crates/vesper-aether:port_snapshot_test
```

The ABBA workload validates and materializes 64 VM slots of 64 pages
each, all sharing one immutable host span.

```
taskset -c 6 cargo +1.100.0 test --release --locked -p vesper-aether --features vesper-port,uffd --lib abba_snapshot_map -- --ignored --nocapture --test-threads=1
```
