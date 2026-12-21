use std::io::Write as _;

#[derive(Default)]
pub struct Frames(Vec<u8>);

impl Frames {
    pub fn number(&mut self, value: impl std::fmt::Display) {
        writeln!(self.0, "{value}").unwrap();
    }

    pub fn push(&mut self, value: impl AsRef<[u8]>) {
        let bytes = value.as_ref();
        self.number(bytes.len());
        self.0.extend_from_slice(bytes);
    }

    pub fn check(self, name: &str) {
        crate::verdict::check(name, &self.0);
    }
}
