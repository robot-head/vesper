# Strata allocation

Use a lexical `region` for temporary storage in a Vesper program. The compiler
checks its lifetime. Use the packages below when implementing a backing store
or managing storage across worker boundaries.

## Lexical storage

```vesper
fn sum() -> u64 {
    region scratch(24) {
        let mut ids = scratch.seq[u32]();
        ids.reserve_exact(4);
        ids.push(7u32);
        ids.push(9u32);
        (ids.try_get(0).unwrap_or(0u32) :> u64)
            +% (ids.try_get(1).unwrap_or(0u32) :> u64)
    }
}
```

The reservation uses 16 bytes. A reserve counts elements in addition to the
current length. Growth at the tip consumes just the additional bytes. Growth
elsewhere charges a new buffer and retains the old range until reclamation.
Use `try_reserve_exact` when the caller can handle exhaustion.

The call form `Region::scoped(24, |cap scratch| { … })` introduces the
same lexical capability as `region scratch(24) { … }`. Its capacity is a
literal byte count or a literal number of KiB, from 1 byte through 1 GiB.
For example, the [log compaction test](../../tests/executable/region-table/src/main.ves)
uses `256.kib()` for a table and its tiled rows. The result of the block
must be independent of the capability.

Consume or drop every sequence in a region before taking a checkpoint
there. A move into a struct, an enum or another binding transfers
ownership. A helper taking an `in` argument leaves the caller's sequence
live. Use a nested region if the helper needs a temporary checkpoint.
Rewind the newest outstanding mark first. Committing an older mark leaves
younger marks valid. A handle uses both a slot and a serial, so reclaiming
and reusing storage cannot revive a stale handle.

The native module backend keeps the region record in the opening stack
frame. It reserves guarded ranges for payloads, allocation records and
checkpoints on first use. Rewind offers whole pages beyond the surviving
prefix back to the OS. The next allocation initializes the bytes it uses.

For `TiledSeq::with_region`, the same cursor pays for the requested rows.
The descriptor and the hot and cold columns share a separate guarded
mapping. Each column grows at a stable address. A partial last tile has
zero-filled lanes that do not count towards the region limit. The mapping
belongs to the sequence and is released when its owner drops.

## A backing store

`bounded_book(capacity, max_align)` tracks the cursor, live records and
marks of one region. Allocation and checkpoint serials share a budget.
Rewind restores the cursor and record count while spent serials stay spent.
Use `region_rewind` to enforce lexical mark order. A backing store drains
`book_take_pending` in the order returned, before reusing or releasing bytes.
The book queues drops in reverse allocation order.

[`@vesper/alloc-vm`](../vesper-alloc-vm/src/lib.ves) pairs the book with
a guarded virtual memory reservation. Pass a distinct identity to
`virtual_arena(identity, capacity)` for each reservation, even when an
address gets reused. The two guard pages and page rounding do not count
towards capacity. `alloc_bytes` and `extend` commit pages on demand.
`read` and `write` validate the key and the entire range before copying.
`reset` invalidates every outstanding key. Consume the linear arena with
`close` on every exit. See the [executable example](../../tests/executable/alloc-vm/src/main.ves).

## Worker-local slabs

Create a `shard_slab(heap, owner, max_pages)` for each owner. Give each pool
a distinct heap identity. Its 64 KiB pages serve 48 classes from 8 bytes to
16 KiB. A `SlabKey` names a generation of one slot. Reads and writes use
the requested length, even when the size class has spare room.

Only the owner mutates the slab. For concurrent returns, create a
`slab_inbox(in slab, workers)` and share the inbox. A remote worker calls
`post` with up to `REMOTE_BATCH` keys. On success it relinquishes those
keys. On failure it retains them and can retry. The owner calls `receive`
to drain published batches and check each generation. The result counts
released and rejected keys separately. See the [fork-join example](../../tests/executable/alloc-shard/src/main.ves).

The [Pulse worker pool](../vesper-pulse/pool/src/lib.ves) uses the same size
classes for fiber records in shared memory. A worker and the injector each
map a 64 KiB page on first use with `mmap` on Linux and macOS or
`VirtualAlloc` on Windows. Stealing a fiber preserves its record's owner.
Under the pool lock, a retiring worker links remote returns into the
owner's cache-line-aligned queue. The owner can reuse a full batch of 64
records or drain a partial batch when its free list empties. The pool unmaps
the pages once the run ends and drivers have returned their last records.
The control block stays allocated so copies of a closed pool handle can
still report that the pool is closed.

## Registered I/O

On Linux, `@vesper/pulse` provides `uring_driver_new_dma(pages)`. It requires
an available `io_uring` ring, 2 MiB huge pages, a memory protection key and
permission to register the buffers. Initialization returns an error if any
of these requirements fails. Use `uring_driver_dma_key` to obtain the key
assigned by the kernel. A cancellation request alone does not return a
buffer. Drain terminal completions before closing the driver. The slab and
key stay live while the kernel can still access a page.

For a Bridge call, use a one-page driver. The protection key covers the
whole registration. `uring_lend_dma(sink driver, in bytes)` refuses a
busy ring, a shared key covering multiple pages, an unprotected mapping
or a length outside 1 byte through 2 MiB. A refusal returns the driver.
On success it clears the page, copies the input and returns a linear
`DmaPage` that owns the driver.

Pass the page as the owner to `@vesper/bridge`'s `prepare_call`. Use
`address()` and `len()` for the `nocapture` byte slice and `key()` for the
caller's domain switch. The caller must enforce the declared permissions
and keep the address within the foreign call. Preparation checks the
arguments and retains the owner on both outcomes. It does not switch
domains or run the foreign code.

Use `copy_to` with a destination of the same length to read back the
result, then consume the loan with `release()` to recover the driver.
To send the result directly to a file or socket, consume the loan with
`submit_write` instead. It returns the driver and submission result.
A successful submission keeps the registered page in use through the
terminal completion. See the [Bridge and Pulse example](../../tests/executable/pulse-dma/src-linux/borrow.ves).
