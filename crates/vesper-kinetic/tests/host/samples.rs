//! Reproducible sample stream for Morton and Lean comparisons.
pub struct SplitMix(pub u64);
impl SplitMix {
    pub fn next(&mut self) -> u64 {
        const STRIDE: u64 = 0x9e37_79b9_7f4a_7c15;
        const MIX_A: u64 = 0xbf58_476d_1ce4_e5b9;
        const MIX_B: u64 = 0x94d0_49bb_1331_11eb;
        const SHIFT_A: u32 = 30;
        const SHIFT_B: u32 = 27;
        const SHIFT_C: u32 = 31;
        self.0 = self.0.wrapping_add(STRIDE);
        let mut z = self.0;
        z = (z ^ (z >> SHIFT_A)).wrapping_mul(MIX_A);
        z = (z ^ (z >> SHIFT_B)).wrapping_mul(MIX_B);
        z ^ (z >> SHIFT_C)
    }
}
