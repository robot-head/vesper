//! BPF ELF emission: round trip through this crate's reader, parsing by
//! aya's object reader, and (when available) kernel validation of the BTF
//! and a load of the program rebuilt from the object.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::corpus::corpus;
use vesper_ebpf::elf::{maps_btf, parse_maps_btf, read_object, write_object};
use vesper_ebpf::mitigator::{MitigatorConfig, build};

observe!(round_trips_every_accepted_corpus_program, facts, {
    for case in corpus().into_iter().filter(|c| c.rule.is_none()) {
        let bytes = write_object(&case.prog).unwrap();
        let back = read_object(&bytes).unwrap();
        facts.push(back.insns);
        facts.push(case.prog.insns);
        facts.push(back.maps);
        facts.push(case.prog.maps);
        facts.push(back.map_relocs);
        facts.push(case.prog.map_relocs);
        facts.push(back.license);
        facts.push(case.prog.license);
    }
});

#[cfg(unix)]
observe!(aya_parses_the_mitigator_object, facts, {
    let p = build(&MitigatorConfig::default()).unwrap();
    let bytes = write_object(&p).unwrap();
    let obj = aya_obj::Object::parse(&bytes).expect("aya-obj parses the object");
    facts.bytes(obj.license.to_str().unwrap().as_bytes());
    let counts = &obj.maps["syn_counts"];
    facts.push((
        counts.map_type(),
        counts.key_size(),
        counts.value_size(),
        counts.max_entries(),
    ));
    let alerts = &obj.maps["syn_alerts"];
    facts.push((alerts.map_type(), alerts.max_entries()));
    let prog = &obj.programs["mitigate_syn_flood"];
    facts.flag(matches!(prog.section, aya_obj::ProgramSection::Xdp { .. }));
    let f = obj.functions.values().next().expect("function");
    facts.count(f.instructions.len());
    facts.count(p.insns.len());
    // aya resolves every map relocation to the fd it is given
    let mut obj = obj;
    let maps: Vec<(String, aya_obj::Map)> = obj
        .maps
        .iter()
        .map(|(n, m)| (n.clone(), m.clone()))
        .collect();
    let fd_of = |n: &str| if n == "syn_counts" { 100 } else { 101 };
    obj.relocate_maps(
        maps.iter().map(|(n, m)| (n.as_str(), fd_of(n), m)),
        &Default::default(),
    )
    .expect("aya relocates the map references");
    let f = obj.functions.values().next().expect("function");
    facts.count(p.map_relocs.len());
    for &(slot, map) in &p.map_relocs {
        let ins = &f.instructions[slot];
        facts.count(ins.src_reg());
        facts.count(map);
        facts.push(ins.imm);
    }
});

observe!(btf_round_trips_and_rejects_garbage, facts, {
    let p = build(&MitigatorConfig::default()).unwrap();
    let (btf, offsets, size) = maps_btf(&p.maps);
    facts.push(offsets);
    facts.count(size);
    let back: Vec<_> = parse_maps_btf(&btf)
        .unwrap()
        .into_iter()
        .map(|(_, d)| d)
        .collect();
    facts.push(&back);
    facts.push(&p.maps);
    facts.flag(parse_maps_btf(&btf[..10]).is_err());
    let mut bad = btf.clone();
    bad[0] = 0;
    facts.flag(parse_maps_btf(&bad).is_err());
    for cut in 0..btf.len() {
        // never panics on truncated input
        let _ = parse_maps_btf(&btf[..cut]);
    }
    facts.flag(read_object(b"not an elf").is_err());
});

#[cfg(target_os = "linux")]
observe!(kernel_accepts_the_btf_and_the_object_program, facts, {
    use vesper_ebpf::kernel;
    if let Err(e) = kernel::probe() {
        eprintln!("kernel BPF evidence unavailable on this host: {e}");
        facts.flag(false);
        facts.verdict(stringify!(kernel_accepts_the_btf_and_the_object_program));
        return;
    }
    facts.flag(true);
    let p = build(&MitigatorConfig::default()).unwrap();
    let (btf, _, _) = maps_btf(&p.maps);
    facts.flag(kernel::load_btf(&btf).is_ok());
    let from_obj = read_object(&write_object(&p).unwrap()).unwrap();
    facts.flag(kernel::load(&from_obj).is_ok());
});
