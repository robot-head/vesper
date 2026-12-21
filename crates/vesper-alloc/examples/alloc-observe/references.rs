//! Region references cannot cross the process boundary. Keep the live
//! handles here and return the values and typed errors of each operation.

use crate::Request;
use vesper_alloc::{Region, RegionConfig, RegionRef};

struct Node {
    value: u32,
    next: Option<RegionRef<Node>>,
}

pub(super) fn observe(request: &mut Request<'_>) {
    let mut region = Region::new(RegionConfig::bounded(request.size())).unwrap();
    match request.word() {
        "cycle" => cycle(&mut region, request.size(), request.size(), request.size()),
        "rewind" => rewind(&mut region, request.size(), request.size(), request.size()),
        "brand" => {
            let foreign = Region::new(RegionConfig::bounded(request.size())).unwrap();
            let owner = region.alloc_value(1u8).unwrap();
            let reference = region.box_ref(&owner).unwrap();
            println!("{:?} {:?}", reference.region(), region.id());
            println!("{:?}", foreign.ref_get(reference).err());
            println!("{:?}", foreign.box_ref(&owner).err());
        }
        _ => panic!("unknown reference operation"),
    }
}

fn cycle(region: &mut Region, nodes: usize, start: usize, steps: usize) {
    let boxes: Vec<_> = (0..nodes)
        .map(|i| {
            region
                .alloc_value(Node {
                    value: i as u32,
                    next: None,
                })
                .ok()
                .unwrap()
        })
        .collect();
    let refs: Vec<_> = boxes.iter().map(|b| region.box_ref(b).unwrap()).collect();
    for i in 0..nodes {
        region.ref_get_mut(refs[i]).unwrap().next = Some(refs[(i + 1) % nodes]);
    }
    let mut at = refs[start];
    for _ in 0..steps {
        let node = region.ref_get(at).unwrap();
        print!("{} ", node.value);
        at = node.next.unwrap();
    }
    let (a, b) = region.ref_get_disjoint_mut(refs[0], refs[1]).unwrap();
    std::mem::swap(&mut a.value, &mut b.value);
    println!("{}", region.ref_get(refs[0]).unwrap().value);
    println!(
        "{:?}",
        region.ref_get_disjoint_mut(refs[start], refs[start]).err()
    );
    let taken = region.take(boxes.into_iter().next().unwrap()).unwrap();
    println!("{} {:?}", taken.value, region.ref_get(refs[0]).err());
    println!("{:?}", region.ref_get_disjoint_mut(refs[0], refs[1]).err());
}

fn rewind(region: &mut Region, before: usize, after: usize, replacement: usize) {
    let keep = region.alloc_value(before as u64).unwrap();
    let keep_ref = region.box_ref(&keep).unwrap();
    let mark = region.checkpoint().unwrap();
    let temp = region.alloc_value(after as u64).unwrap();
    let temp_ref = region.box_ref(&temp).unwrap();
    let copy = temp_ref;
    region.rewind(mark).unwrap();
    println!(
        "{:?} {}",
        region.ref_get(copy).err(),
        region.ref_get(keep_ref).unwrap()
    );
    let again = region.alloc_value(replacement as u64).unwrap();
    println!(
        "{:?} {}",
        region.ref_get(temp_ref).err(),
        region.get(&again).unwrap()
    );
    println!("{:?}", region.box_ref(&temp).err());
    region.reset().unwrap();
    println!("{:?}", region.ref_get(keep_ref).err());
}
