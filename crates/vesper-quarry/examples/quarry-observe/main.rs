//! Host observations for the Quarry Anvil suite. Request selection,
// workload generation and transcript comparison live in the Vesper caller.
mod device;
mod direct;
mod durable;
mod memory;
mod pages;
mod pool;
mod protocol;
mod sim_device;
mod wal;

const STORE: &str = "outer/store";
const PACKET: &str = "packet";

fn main() {
    let request = std::env::args().nth(1).expect("missing request");
    let input = || std::fs::read_to_string(PACKET).unwrap();
    match request.as_str() {
        direct::PREFER | direct::REQUIRE | direct::RECOVER => direct::observe(&request),
        "device" => device::observe(&input()),
        "simulation" => sim_device::observe(&input()),
        "pages" => pages::observe(&std::fs::read(PACKET).unwrap()),
        "pins" => pool::observe_owners(&input()),
        "pool" => pool::observe(&input()),
        "memory" => memory::observe(&input()),
        "wal" => wal::observe(&input()),
        "durable" => durable::observe(),
        _ => panic!("unknown Quarry operation"),
    }
}
