const BINARY: &str = "VESPER_TENSOR_HOST";
const SUITE: &str = "tensor-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;

impl Trace {
    pub fn tokens(&mut self, values: &[u32]) {
        let bits: Vec<_> = values.iter().flat_map(|x| x.to_le_bytes()).collect();
        self.bytes(&bits);
    }

    pub fn matrix(&mut self, m: &vesper_tensor::quant::Matrix) {
        self.push((m.rows(), m.cols(), m.format(), m.scale().to_bits()));
        if let Some(values) = m.as_f32() {
            self.floats(values);
        } else {
            self.bytes(m.raw_bytes().unwrap());
        }
    }

    pub fn floats(&mut self, values: &[f32]) {
        let bits: Vec<_> = values.iter().flat_map(|x| x.to_le_bytes()).collect();
        self.bytes(&bits);
    }
}
