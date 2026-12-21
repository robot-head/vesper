//! ETE / ETMv4 element decoding against streams from an encoder written here
//! from the packet tables, independently of the decoder. No trace captured
//! on Arm hardware is used.

pub mod verdict;
use verdict::{Pairs, observe};
use vesper_chrono::ete::{EteDecoder, EteElement, EteElementAt, EteError};

impl Pairs {
    fn decode_elements(&self, bytes: &[u8]) -> Result<Vec<EteElementAt>, EteError> {
        let actual = vesper_chrono::ete::decode_elements(bytes);
        self.record(&actual, EteDecoder::new(bytes).collect());
        actual
    }
}

#[derive(Default)]
struct Enc(Vec<u8>);

impl Enc {
    fn async_(&mut self) -> &mut Self {
        self.0.extend_from_slice(&[0; 11]);
        self.0.push(0x80);
        self
    }
    fn uleb(&mut self, mut v: u64) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 {
                self.0.push(b);
                return;
            }
            self.0.push(b | 0x80);
        }
    }
    fn trace_info(&mut self, info: Option<u64>, key: Option<u64>) -> &mut Self {
        self.0.push(0x01);
        self.0
            .push(u8::from(info.is_some()) | (u8::from(key.is_some()) << 1));
        if let Some(v) = info {
            self.uleb(v);
        }
        if let Some(v) = key {
            self.uleb(v);
        }
        self
    }
    fn trace_on(&mut self) -> &mut Self {
        self.0.push(0x04);
        self
    }
    /// Timestamp updating the low `7 * n` bits (n <= 8), or all 64 (n = 9).
    fn timestamp(&mut self, value: u64, n: usize, cc: Option<u64>) -> &mut Self {
        self.0.push(if cc.is_some() { 0x03 } else { 0x02 });
        for i in 0..n {
            if i == 8 {
                self.0.push((value >> 56) as u8);
            } else {
                let more = i + 1 < n;
                self.0
                    .push(((value >> (7 * i)) & 0x7f) as u8 | if more { 0x80 } else { 0 });
            }
        }
        if let Some(cc) = cc {
            self.uleb(cc);
        }
        self
    }
    fn long64_is0(&mut self, a: u64) -> &mut Self {
        self.0.push(0x9d);
        self.addr64_is0(a);
        self
    }
    fn addr64_is0(&mut self, a: u64) {
        self.0.push(((a >> 2) & 0x7f) as u8);
        self.0.push(((a >> 9) & 0x7f) as u8);
        for i in 2..8 {
            self.0.push((a >> (8 * i)) as u8);
        }
    }
    fn long32_is1(&mut self, a: u32) -> &mut Self {
        self.0.push(0x9b);
        self.0.push(((a >> 1) & 0x7f) as u8);
        for i in 1..4 {
            self.0.push((a >> (8 * i)) as u8);
        }
        self
    }
    fn short_is0(&mut self, a: u64, two: bool) -> &mut Self {
        self.0.push(0x95);
        self.0
            .push(((a >> 2) & 0x7f) as u8 | if two { 0x80 } else { 0 });
        if two {
            self.0.push((a >> 9) as u8);
        }
        self
    }
    fn short_is1(&mut self, a: u64) -> &mut Self {
        self.0.push(0x96);
        self.0.push(((a >> 1) & 0x7f) as u8);
        self
    }
    fn exact(&mut self, i: u8) -> &mut Self {
        self.0.push(0x90 + i);
        self
    }
    fn ctx_payload(&mut self, el: u8, sf: bool, ns: bool, vmid: Option<u8>, cid: Option<u32>) {
        self.0.push(
            el | (u8::from(sf) << 4)
                | (u8::from(ns) << 5)
                | (u8::from(vmid.is_some()) << 6)
                | (u8::from(cid.is_some()) << 7),
        );
        if let Some(v) = vmid {
            self.0.push(v);
        }
        if let Some(c) = cid {
            self.0.extend_from_slice(&c.to_le_bytes());
        }
    }
    fn context(&mut self, el: u8, vmid: Option<u8>, cid: Option<u32>) -> &mut Self {
        self.0.push(0x81);
        self.ctx_payload(el, true, true, vmid, cid);
        self
    }
    fn same_context(&mut self) -> &mut Self {
        self.0.push(0x80);
        self
    }
    fn addr_ctx64_is0(&mut self, a: u64, el: u8, cid: u32) -> &mut Self {
        self.0.push(0x85);
        self.addr64_is0(a);
        self.ctx_payload(el, true, false, None, Some(cid));
        self
    }
    fn exception(&mut self, ty: u16, ret: u64) -> &mut Self {
        self.0.push(0x06);
        let wide = ty >= 32;
        self.0
            .push((((ty & 0x1f) as u8) << 1) | if wide { 0x80 } else { 0 });
        if wide {
            self.0.push((ty >> 5) as u8 & 0x1f);
        }
        self.long64_is0(ret)
    }
    fn exception_return(&mut self) -> &mut Self {
        self.0.push(0x07);
        self
    }
    fn raw(&mut self, b: &[u8]) -> &mut Self {
        self.0.extend_from_slice(b);
        self
    }
}

impl Pairs {
    fn elements(&self, e: &Enc) -> Vec<EteElement> {
        self.decode_elements(&e.0)
            .unwrap()
            .into_iter()
            .map(|e| e.element)
            .collect()
    }
}
fn atoms(e: &[EteElement]) -> String {
    e.iter()
        .map(|e| match e {
            EteElement::Atom { executed: true } => 'E',
            EteElement::Atom { executed: false } => 'N',
            _ => '?',
        })
        .collect()
}

observe!(instruction_trace_elements_decode, facts, {
    let pairs = Pairs::default();
    let mut e = Enc::default();
    e.async_()
        .trace_info(Some(1), Some(0x1234))
        .trace_on()
        .context(1, Some(7), Some(0xdead_beef))
        .long64_is0(0xffff_0000_0040_1000)
        .timestamp(0x0123_4567_89ab_cdef, 9, None)
        .short_is0(0xffff_0000_0040_1234, true)
        .short_is0(0x0000_0000_0000_0040, false)
        .exact(1)
        .timestamp(0x55, 1, Some(300))
        .addr_ctx64_is0(0x7000, 0, 42)
        .exception(14, 0x8000)
        .exception(0x2a5, 0x9000)
        .exception_return()
        .same_context()
        .long32_is1(0x1234_5679)
        .short_is1(0x0000_0000_0000_00f2)
        .raw(&[0x00, 0x05, 0x00, 0x03, 0x70, 0x73]);
    let got = pairs.elements(&e);

    facts.count(got.len());
    for element in got {
        facts.push(element);
    }
    pairs.finish(&mut facts);
});

observe!(every_atom_format, facts, {
    let pairs = Pairs::default();
    let mut e = Enc::default();
    e.async_().raw(&[
        0xf7, // f1: E
        0xf6, // f1: N
        0xd9, // f2: bits 01 -> E N
        0xfd, // f3: bits 101 -> E N E
        0xdc, // f4: N E E E
        0xdd, // f4: N N N N
        0xde, // f4: N E N E
        0xdf, // f4: E N E N
        0xf5, // f5: E E E E N
        0xd5, // f5: N N N N N
        0xd6, // f5: N E N E N
        0xd7, // f5: E N E N E
        0xc0, // f6: count 0 -> 3 E then E
        0xe2, // f6: count 2 -> 5 E then N
    ]);
    let got = pairs.elements(&e);
    facts.push(got[0]);
    facts.bytes(atoms(&got[1..]).as_bytes());
    pairs.finish(&mut facts);
});

observe!(malformed_streams_are_typed_errors, facts, {
    let pairs = Pairs::default();
    let with = |tail: &[u8]| {
        let mut e = Enc::default();
        e.async_().raw(tail);
        pairs.decode_elements(&e.0).unwrap_err()
    };

    facts.push(pairs.decode_elements(&[0x04]).unwrap_err());
    facts.push(pairs.decode_elements(&[0; 11]).unwrap_err());
    facts.push(EteDecoder::sync(&[1, 2, 3]).unwrap_err());
    facts.push(with(&[0x9d, 1, 2, 3]));
    facts.push(with(&[0x95]));
    facts.push(with(&[0x95, 0x80]));
    facts.push(with(&[0x81, 0x80, 1]));
    facts.push(with(&[0x00, 0x07]));
    facts.push(with(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x81]));
    facts.push(with(&[0x2d]));
    facts.push(with(&[0x9f]));
    facts.push(with(&[0x06, 0x02, 0x04]));
    facts.push(with(&[0x06, 0x02]));
    facts.push(with(&[0x06, 0x82, 0x80]));
    facts.push(with(&[0x92]));
    facts.push(with(&[0x01, 0x01, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]));
    // Elements decoded before an error are still delivered, then the error.
    let mut e = Enc::default();
    e.async_().trace_on().raw(&[0x9f]);
    let all: Vec<_> = EteDecoder::new(&e.0).collect();
    facts.count(all.len());
    for item in all {
        facts.flag(item.is_ok());
    }
    // Sync skips leading junk.
    let mut e = Enc::default();
    e.raw(&[0x13, 0x37]).async_().trace_on();
    let got: Vec<_> = EteDecoder::sync(&e.0)
        .unwrap()
        .map(|x| x.unwrap().element)
        .collect();
    facts.push(got);
    pairs.finish(&mut facts);
});

observe!(arbitrary_bytes_never_panic, facts, {
    facts.bytes(b"ETE");
    let pairs = Pairs::default();
    let mut state = 0x0123_4567_89ab_cdefu64;
    for len in 0..500usize {
        let mut e = Enc::default();
        e.async_();
        for _ in 0..len % 48 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            e.0.push(state as u8);
        }
        let _ = pairs.decode_elements(&e.0);
    }
    pairs.finish(&mut facts);
});
