@group(0) @binding(0) var<storage, read_write> b: array<u32>;
@compute @workgroup_size(1) fn m() {
    let n = b[0u];
    let zero = b[1u];
    b[0u] = 1u << n;
    b[1u] = 7u / zero;
    b[2u] = 7u % zero;
    b[3u] = 64u >> n;
}
