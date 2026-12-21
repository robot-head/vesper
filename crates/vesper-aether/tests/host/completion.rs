//! Queue submissions and the completions returned by the guest driver.
use super::observe::Trace;

impl Trace {
    pub fn completed(&mut self, posted: u16, completion: Option<(u16, u32)>) {
        self.words(&[posted.into(), completion.is_some().into()]);
        if let Some((id, bytes)) = completion {
            self.words(&[id.into(), bytes.into()]);
        }
    }

    pub fn response(&mut self, value: impl std::fmt::Debug) {
        self.bytes(format!("{value:?}").as_bytes());
    }
}
