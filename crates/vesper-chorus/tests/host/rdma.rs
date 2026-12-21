//! Software RDMA model: registration, leases, use-after-deregister.

pub mod verdict;
use verdict::observe;
use vesper_chorus::rdma::{Access, RdmaFabric};

const RW: Access = Access { remote_write: true };
const RO: Access = Access {
    remote_write: false,
};

observe!(host_buffer_is_immutable_until_the_completion, facts, {
    let fabric = RdmaFabric::new(2);
    let src = fabric.register(0, b"batch-0001".to_vec(), RO).unwrap();
    let dst = fabric.register(1, vec![0; 16], RW).unwrap();
    let lease = fabric
        .post_write_with_imm(src.local_key(), 0, 10, dst.grant(), 3, 0xabcd)
        .unwrap();
    // Neither mutation nor deregistration while in flight.
    facts.push(fabric.write_local(&src, 0, b"XXXX"));
    let (err, src) = fabric.deregister(src).err().unwrap();
    facts.push(err);
    // Not complete until the RNIC runs.
    let lease = fabric.poll_wc(lease).err().unwrap();
    facts.count(fabric.progress(16));
    let wc = fabric.poll_wc(lease).ok().unwrap().unwrap();
    facts.push((wc.status, wc.bytes));
    let remote = fabric.read_remote(dst.grant()).unwrap();
    facts.bytes(&remote[3..13]);
    let imm = fabric.poll_recv(1).unwrap();
    facts.count(imm.from);
    facts.count(imm.imm);
    facts.count(imm.bytes);
    // Now the host owns the buffer again.
    fabric.write_local(&src, 0, b"batch-0002").unwrap();
    facts.bytes(&fabric.deregister(src).unwrap());
    fabric.deregister(dst).unwrap();
    facts.push(fabric.leaks());
});

observe!(use_after_deregister_is_a_typed_error, facts, {
    let fabric = RdmaFabric::new(2);
    let src = fabric.register(0, vec![7; 8], RO).unwrap();
    let key = src.local_key();
    fabric.deregister(src).unwrap();
    let dst = fabric.register(1, vec![0; 8], RW).unwrap();
    facts.push(
        fabric
            .post_write_with_imm(key, 0, 8, dst.grant(), 0, 0)
            .err(),
    );
    // A stale remote grant: the target deregistered (and a new region took
    // its slot) before the write executed.
    let src = fabric.register(0, vec![7; 8], RO).unwrap();
    let stale = dst.grant();
    let lease = fabric
        .post_write_with_imm(src.local_key(), 0, 8, stale, 0, 0)
        .unwrap();
    fabric.deregister(dst).unwrap();
    let fresh = fabric.register(1, vec![0; 8], RW).unwrap();
    facts.push(fabric.await_wc(lease));
    facts.push(fabric.read_remote(fresh.grant()).unwrap());
    facts.flag(fabric.poll_recv(1).is_none());
    // The failed lease still unpinned the source.
    fabric.deregister(src).unwrap();
    fabric.deregister(fresh).unwrap();
    facts.push(fabric.leaks());
});

observe!(bounds_and_access_are_checked, facts, {
    let fabric = RdmaFabric::new(2);
    let src = fabric.register(0, vec![1; 8], RO).unwrap();
    let ro = fabric.register(1, vec![0; 8], RO).unwrap();
    let small = fabric.register(1, vec![0; 4], RW).unwrap();
    facts.push(
        fabric
            .post_write_with_imm(src.local_key(), 4, 8, small.grant(), 0, 0)
            .err(),
    );
    facts.push(
        fabric
            .post_write_with_imm(src.local_key(), u64::MAX, 2, small.grant(), 0, 0)
            .err(),
    );
    let l = fabric
        .post_write_with_imm(src.local_key(), 0, 8, ro.grant(), 0, 0)
        .unwrap();
    facts.push(fabric.await_wc(l));
    let l = fabric
        .post_write_with_imm(src.local_key(), 0, 8, small.grant(), 0, 0)
        .unwrap();
    facts.push(fabric.await_wc(l));
    let l = fabric
        .post_write_with_imm(src.local_key(), 0, 4, small.grant(), u64::MAX, 0)
        .unwrap();
    facts.push(fabric.await_wc(l));
    facts.push(fabric.write_local(&src, 6, &[0; 4]).err());
    facts.push(fabric.register(9, vec![], RW).err());
    for r in [src, ro, small] {
        fabric.deregister(r).unwrap();
    }
});

observe!(dropped_leases_and_regions_are_counted_leaks, facts, {
    let fabric = RdmaFabric::new(2);
    let src = fabric.register(0, vec![1; 8], RO).unwrap();
    let dst = fabric.register(1, vec![0; 8], RW).unwrap();
    let lease = fabric
        .post_write_with_imm(src.local_key(), 0, 8, dst.grant(), 0, 0)
        .unwrap();
    drop(lease);
    facts.push(fabric.leaks());
    // The source stays pinned forever: it can never be deregistered or
    // mutated again.
    fabric.progress(16);
    facts.push(fabric.write_local(&src, 0, &[2]).err());
    let (_, src) = fabric.deregister(src).err().unwrap();
    drop(src);
    drop(dst);
    facts.push(fabric.leaks());
});

observe!(leases_are_bound_to_their_fabric, facts, {
    let a = RdmaFabric::new(1);
    let b = RdmaFabric::new(1);
    let src = a.register(0, vec![1; 4], RW).unwrap();
    let lease = a
        .post_write_with_imm(src.local_key(), 0, 4, src.grant(), 0, 0)
        .unwrap();
    facts.push(b.await_wc(lease));
    // The foreign attempt consumed nothing on `a`, but the lease is gone:
    // counted as a leak on `a`.
    facts.count(a.leaks().0);
    let (_, src) = a.deregister(src).err().unwrap();
    drop(src);
});

observe!(handles_from_another_fabric_are_rejected, facts, {
    let a = RdmaFabric::new(1);
    let b = RdmaFabric::new(1);
    let ra = a.register(0, vec![1; 4], RW).unwrap();
    let rb = b.register(0, vec![2; 4], RW).unwrap();
    // Same node, slot and generation on both fabrics: identity must decide.
    facts.push(a.write_local(&rb, 0, &[9]));
    facts.push(a.read_local(&rb));
    facts.push(
        a.post_write_with_imm(rb.local_key(), 0, 4, ra.grant(), 0, 0)
            .err(),
    );
    facts.push(
        a.post_write_with_imm(ra.local_key(), 0, 4, rb.grant(), 0, 0)
            .err(),
    );
    facts.flag(a.read_remote(rb.grant()).is_none());
    let (err, rb) = a.deregister(rb).err().unwrap();
    facts.push(err);
    facts.push(a.read_local(&ra).unwrap());
    facts.push(b.deregister(rb).unwrap());
    a.deregister(ra).unwrap();
    facts.push((a.leaks(), b.leaks()));
});
