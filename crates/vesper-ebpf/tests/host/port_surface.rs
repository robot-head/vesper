//! The small ported functions no other test file pins down: map validation,
//! the helper and license tables, the kind numbers, and every outcome of the
//! stack bound.

pub mod verdict;
use verdict::observe;
use vesper_ebpf::callgraph::{CallGraph, FnId, FnNode, check_stack};
use vesper_ebpf::helpers as h;
use vesper_ebpf::{MapDef, MapKind, ProgramType};

observe!(map_definitions_are_validated_rule_by_rule, facts, {
    let mut inspect = |d: MapDef| match d.validate() {
        Ok(()) => facts.flag(true),
        Err(reason) => {
            facts.flag(false);
            facts.bytes(reason.as_bytes());
        }
    };
    inspect(MapDef::new("counts", MapKind::Hash, 4, 8, 1024));
    inspect(MapDef::new("a", MapKind::Array, 4, 1 << 20, 1));
    inspect(MapDef::new("fifteen_bytes__", MapKind::LruHash, 512, 8, 1));
    inspect(MapDef::ringbuf("events", 4096));
    inspect(MapDef::ringbuf("events", 1 << 24));
    inspect(MapDef::prog_array("jumps", 8));
    inspect(MapDef::new("", MapKind::Hash, 4, 8, 1));
    inspect(MapDef::new("sixteen_bytes___", MapKind::Hash, 4, 8, 1));
    inspect(MapDef::new("caf\u{e9}", MapKind::Hash, 4, 8, 1));
    inspect(MapDef::new("r", MapKind::RingBuf, 4, 0, 4096));
    inspect(MapDef::ringbuf("r", 2048));
    inspect(MapDef::ringbuf("r", 4096 + 4096 / 2));
    inspect(MapDef::new("m", MapKind::Hash, 4, 8, 0));
    inspect(MapDef::new("m", MapKind::Hash, 4, 0, 1));
    inspect(MapDef::new("m", MapKind::PerCpuArray, 8, 8, 1));
    inspect(MapDef::new("m", MapKind::ProgArray, 4, 8, 1));
    inspect(MapDef::new("m", MapKind::Hash, 0, 8, 1));
    inspect(MapDef::new("m", MapKind::PerCpuHash, 513, 8, 1));
    inspect(MapDef::new("m", MapKind::Hash, 4, (1 << 20) + 1, 1));
});

const KINDS: [MapKind; 7] = [
    MapKind::Hash,
    MapKind::Array,
    MapKind::PerCpuHash,
    MapKind::PerCpuArray,
    MapKind::LruHash,
    MapKind::RingBuf,
    MapKind::ProgArray,
];

observe!(kind_numbers_round_trip, facts, {
    let numbers: Vec<u32> = KINDS.iter().map(|k| k.kernel_type()).collect();
    facts.push(numbers);
    for k in KINDS {
        facts.push(MapKind::from_kernel_type(k.kernel_type()));
        facts.push(Some(k));
    }
    let arrays: Vec<bool> = KINDS.iter().map(|k| k.is_array()).collect();
    facts.push(arrays);
    let progs: Vec<u32> = ProgramType::ALL.iter().map(|p| p.kernel_type()).collect();
    facts.push(progs);
    for p in ProgramType::ALL {
        facts.push(ProgramType::from_kernel_type(p.kernel_type()));
        facts.push(Some(p));
        facts.push(p.has_packet());
        facts.push(!p.is_tracing());
        facts.push(p.test_runnable());
        facts.push(p.has_packet());
    }
    for t in [0, 4, 7, 8, 10, 26, 28, u32::MAX] {
        facts.flag(MapKind::from_kernel_type(t).is_none());
        if t != 2 && t != 3 && t != 5 && t != 6 {
            facts.flag(ProgramType::from_kernel_type(t).is_none());
        }
    }
});

observe!(helper_table_matches_the_kernel_protos, facts, {
    // Rows: Xdp, SchedCls, Tracepoint, Kprobe.
    facts.count(h::SUPPORTED.len());
    for &(id, name) in h::SUPPORTED {
        facts.count(id);
        facts.push(h::name(id));
        facts.push(Some(name));
        let got: Vec<bool> = ProgramType::ALL
            .iter()
            .map(|&p| h::allowed(p, id))
            .collect();
        for allowed in got {
            facts.flag(allowed);
        }
    }
    for id in [-1, 0, 4, 6, 13, 45, 85, 134, 180, 182, i32::MAX] {
        facts.flag(h::name(id).is_none());
        for p in ProgramType::ALL {
            facts.flag(h::allowed(p, id));
        }
    }
});

observe!(gpl_compatible_licenses_are_exact, facts, {
    for l in [
        "GPL",
        "GPL v2",
        "GPL and additional rights",
        "Dual BSD/GPL",
        "Dual MIT/GPL",
        "Dual MPL/GPL",
    ] {
        facts.flag(h::gpl_compatible(l));
    }
    for l in ["", "gpl", "GPL ", "MIT", "Dual MIT/GPL\0", "Proprietary"] {
        facts.flag(h::gpl_compatible(l));
    }
});

fn graph(frames: &[u32], calls: &[(u32, u32)]) -> CallGraph {
    CallGraph {
        functions: frames
            .iter()
            .enumerate()
            .map(|(i, &frame_bytes)| FnNode {
                id: FnId(i as u32),
                name: format!("f{i}"),
                frame_bytes,
            })
            .collect(),
        calls: calls.iter().map(|&(a, b)| (FnId(a), FnId(b))).collect(),
        indirect: Vec::new(),
    }
}

observe!(stack_bound_reports_every_outcome, facts, {
    // Worst path 0 -> 2 -> 3 (64 + 256 + 192), duplicate edges counted once.
    let g = graph(
        &[64, 128, 256, 192],
        &[(0, 1), (0, 2), (2, 3), (0, 2), (1, 3)],
    );
    facts.push(check_stack(&g, FnId(0), 512, 8));
    facts.push(check_stack(&g, FnId(0), 511, 8));
    facts.push(check_stack(&g, FnId(0), 512, 2));
    let cyc = graph(&[8, 8, 8], &[(0, 1), (1, 2), (2, 1)]);
    facts.push(check_stack(&cyc, FnId(0), 512, 8));
    let unknown = graph(&[8], &[(0, 7)]);
    facts.push(check_stack(&unknown, FnId(0), 512, 8));
    facts.push(check_stack(&graph(&[8], &[]), FnId(3), 512, 8));
    let mut ind = graph(&[8, 8], &[(0, 1)]);
    ind.indirect.push(FnId(1));
    facts.push(check_stack(&ind, FnId(0), 512, 8));
    // Frame sums saturate instead of wrapping.
    let huge = graph(&[u32::MAX, u32::MAX], &[(0, 1)]);
    facts.push(check_stack(&huge, FnId(0), u32::MAX, 8));
    // A leaf root alone.
    facts.push(check_stack(&graph(&[24], &[]), FnId(0), 512, 1));
});

observe!(implementation_follows_the_feature, facts, {
    facts.bytes(vesper_ebpf::IMPLEMENTATION.as_bytes());
});
