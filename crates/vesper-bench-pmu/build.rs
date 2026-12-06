fn main() {
    vesper_port_harness::Port::new("bench_pmu", "vesper")
        .binding("port/binding.rs")
        .build();
}
