// The native experiments resume the decoded checkpoint. Vesper receives
// the entire image, Rust decoder result and original checkpoint for each
// comparison, including failures on deliberately damaged images.
use crate::verdict::Pairs;
use vesper_chrono::checkpoint::vesper;
use vesper_chrono::{ActivationCheckpoint, CheckpointError, CheckpointLimits};

impl Pairs {
    pub fn encode(&self, cp: &ActivationCheckpoint) -> Vec<u8> {
        let actual = vesper::encode(cp).unwrap();
        self.record(&actual, cp.encode());
        actual
    }

    pub fn decode(
        &self,
        bytes: &[u8],
        limits: &CheckpointLimits,
    ) -> Result<ActivationCheckpoint, CheckpointError> {
        let actual = vesper::decode(bytes, limits);
        self.record(&actual, ActivationCheckpoint::decode(bytes, limits));
        actual
    }

    pub fn round_trip(&self, cp: ActivationCheckpoint) -> ActivationCheckpoint {
        let actual = self
            .decode(&self.encode(&cp), &CheckpointLimits::default())
            .unwrap();
        self.record(&actual, cp);
        actual
    }
}
