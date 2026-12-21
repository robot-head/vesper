//! Intel PT packet decoding and flow reconstruction against streams built by
//! an encoder written here from the SDM packet tables, independently of the
//! decoder. Opt in to the LLDB recording with `VESPER_LLDB_INTELPT`.

pub mod verdict;
use verdict::{Pairs, observe};
use vesper_chrono::ipt::{PSB_BYTES, PtDecoder, PtError, PtPacket, PtPacketAt};
use vesper_chrono::ipt_flow::{BranchKind, CodeImage, FlowError, FlowLimits, FlowTrace};

impl Pairs {
    fn decode_packets(&self, bytes: &[u8]) -> Result<Vec<PtPacketAt>, PtError> {
        let actual = vesper_chrono::ipt::decode_packets(bytes);
        self.record(&actual, PtDecoder::new(bytes).collect());
        actual
    }

    fn reconstruct(
        &self,
        packets: &[PtPacketAt],
        image: &CodeImage<'_>,
        limits: FlowLimits,
    ) -> Result<FlowTrace, FlowError> {
        let actual = vesper_chrono::trace::reconstruct_pt(packets, image, limits);
        self.record(
            &actual,
            vesper_chrono::ipt_flow::reconstruct(packets, image, limits),
        );
        actual
    }
}

/// Packet encoder (Intel SDM Vol. 3C, Intel PT packet definitions).
#[derive(Default)]
struct Enc(Vec<u8>);

const TIP: u8 = 0x0d;
const PGE: u8 = 0x11;
const PGD: u8 = 0x01;
const FUP: u8 = 0x1d;

impl Enc {
    fn psb(&mut self) -> &mut Self {
        for _ in 0..8 {
            self.0.extend_from_slice(&[0x02, 0x82]);
        }
        self
    }
    fn psbend(&mut self) -> &mut Self {
        self.0.extend_from_slice(&[0x02, 0x23]);
        self
    }
    fn pad(&mut self) -> &mut Self {
        self.0.push(0);
        self
    }
    fn ovf(&mut self) -> &mut Self {
        self.0.extend_from_slice(&[0x02, 0xf3]);
        self
    }
    fn stop(&mut self) -> &mut Self {
        self.0.extend_from_slice(&[0x02, 0x83]);
        self
    }
    /// Short TNT: up to 6 bits, oldest first, then a stop bit, shifted past
    /// the 0 header bit.
    fn tnt<const N: usize>(&mut self, taken: &[bool; N]) -> &mut Self {
        const MAX_SHORT: usize = 6;
        const {
            if N == 0 || N > MAX_SHORT {
                panic!("invalid short TNT fixture width");
            }
        }
        let mut v: u8 = 1;
        for t in taken {
            v = (v << 1) | u8::from(*t);
        }
        self.0.push(v << 1);
        self
    }
    fn long_tnt<const N: usize>(&mut self, taken: &[bool; N]) -> &mut Self {
        const MAX_LONG: usize = 47;
        const {
            if N == 0 || N > MAX_LONG {
                panic!("invalid long TNT fixture width");
            }
        }
        let mut v: u64 = 1;
        for t in taken {
            v = (v << 1) | u64::from(*t);
        }
        self.0.extend_from_slice(&[0x02, 0xa3]);
        self.0.extend_from_slice(&v.to_le_bytes()[..6]);
        self
    }
    fn ip(&mut self, opcode: u8, ip_bytes: u8, ip: u64) -> &mut Self {
        self.0.push((ip_bytes << 5) | opcode);
        let n = match ip_bytes {
            0 => 0,
            1 => 2,
            2 => 4,
            3 | 4 => 6,
            6 => 8,
            _ => panic!("reserved"),
        };
        self.0.extend_from_slice(&ip.to_le_bytes()[..n]);
        self
    }
    fn pip(&mut self, cr3: u64, nr: bool) -> &mut Self {
        let payload = ((cr3 >> 5) << 1) | u64::from(nr);
        self.0.extend_from_slice(&[0x02, 0x43]);
        self.0.extend_from_slice(&payload.to_le_bytes()[..6]);
        self
    }
    fn mode_exec(&mut self, l: bool, d: bool) -> &mut Self {
        self.0
            .extend_from_slice(&[0x99, u8::from(l) | (u8::from(d) << 1)]);
        self
    }
    fn mode_tsx(&mut self, intx: bool, abort: bool) -> &mut Self {
        self.0
            .extend_from_slice(&[0x99, 0x20 | u8::from(intx) | (u8::from(abort) << 1)]);
        self
    }
    fn cbr(&mut self, ratio: u8) -> &mut Self {
        self.0.extend_from_slice(&[0x02, 0x03, ratio, 0]);
        self
    }
    fn tsc(&mut self, tsc: u64) -> &mut Self {
        self.0.push(0x19);
        self.0.extend_from_slice(&tsc.to_le_bytes()[..7]);
        self
    }
    fn mtc(&mut self, ctc: u8) -> &mut Self {
        self.0.extend_from_slice(&[0x59, ctc]);
        self
    }
    fn cyc(&mut self, mut cycles: u64) -> &mut Self {
        let mut first = 0b11 | (((cycles & 0x1f) as u8) << 3);
        cycles >>= 5;
        if cycles != 0 {
            first |= 0b100;
        }
        self.0.push(first);
        while cycles != 0 {
            let mut b = ((cycles & 0x7f) as u8) << 1;
            cycles >>= 7;
            if cycles != 0 {
                b |= 1;
            }
            self.0.push(b);
        }
        self
    }
    fn tma(&mut self, ctc: u16, fc: u16) -> &mut Self {
        let c = ctc.to_le_bytes();
        self.0
            .extend_from_slice(&[0x02, 0x73, c[0], c[1], 0, fc as u8, (fc >> 8) as u8 & 1]);
        self
    }
    fn bytes(&self) -> Vec<u8> {
        self.0.clone()
    }
}

impl Pairs {
    fn packets(&self, bytes: &[u8]) -> Vec<PtPacket> {
        self.decode_packets(bytes)
            .unwrap()
            .into_iter()
            .map(|p| p.packet)
            .collect()
    }
}
observe!(every_packet_kind_decodes, facts, {
    let pairs = Pairs::default();
    let mut e = Enc::default();
    e.pad()
        .psb()
        .pip(0x1234_5000, true)
        .mode_exec(true, false)
        .mode_tsx(false, false)
        .cbr(42)
        .tsc(0x00ab_cdef_0123_4567)
        .tma(0xbeef, 0x1ff)
        .psbend()
        .ip(PGE, 6, 0xffff_8000_0040_1000)
        .tnt(&[true, false, true])
        .long_tnt(&[true; 40])
        .mtc(7)
        .cyc(3)
        .cyc(0x1234_5678)
        .ip(TIP, 1, 0x2222)
        .ip(FUP, 2, 0x3333_4444)
        .ip(PGD, 0, 0)
        .ovf()
        .stop();
    let got = pairs.packets(&e.bytes());

    facts.count(got.len());
    for packet in &got {
        facts.push(packet);
    }
    // TNT bit order is oldest first.
    let PtPacket::Tnt { tnt, .. } = got[10] else {
        unreachable!()
    };
    facts.push(tnt.iter().collect::<Vec<_>>());
    pairs.finish(&mut facts);
});

observe!(ip_compression_modes_and_psb_reset, facts, {
    let pairs = Pairs::default();
    let last = 0xffff_8000_1234_5678u64;
    let mut e = Enc::default();
    e.psb()
        .ip(TIP, 6, last)
        .ip(TIP, 1, 0xabcd) // upper 48 from last
        .ip(TIP, 2, 0x1111_2222) // upper 32 from last
        .ip(TIP, 3, 0x8000_0000_1000) // sign-extended 48
        .ip(TIP, 3, 0x7fff_0000_1000)
        .ip(TIP, 4, 0x0000_9999_0000) // upper 16 from last (0x0000 now)
        .psb() // resets last IP to 0
        .ip(TIP, 1, 0x4242);
    let ips: Vec<u64> = pairs
        .packets(&e.bytes())
        .into_iter()
        .filter_map(|p| match p {
            PtPacket::Ip { ip, .. } => ip,
            _ => None,
        })
        .collect();
    facts.count(ips.len());
    facts.words(&ips);
    // Suppressed IPs leave the last IP alone.
    let mut e = Enc::default();
    e.psb().ip(TIP, 6, 0x5000).ip(PGD, 0, 0).ip(TIP, 1, 0x10);
    let mut d = PtDecoder::new(&e.0);
    let all: Vec<_> = d.by_ref().collect::<Result<_, _>>().unwrap();
    facts.count(all.len());
    facts.count(d.last_ip());
    pairs.finish(&mut facts);
});

observe!(malformed_and_truncated_packets_are_typed_errors, facts, {
    let pairs = Pairs::default();
    let psb = PSB_BYTES.to_vec();
    let with = |tail: &[u8]| {
        let mut v = psb.clone();
        v.extend_from_slice(tail);
        pairs.decode_packets(&v).unwrap_err()
    };

    facts.push(
        pairs
            .decode_packets(&[0x00, 0x19, 0, 0, 0, 0, 0, 0, 0])
            .unwrap_err(),
    );
    facts.push(with(&[0x19, 1, 2]));
    facts.push(with(&[(0b101 << 5) | TIP]));
    facts.push(with(&[(0b111 << 5) | FUP, 0, 0, 0, 0, 0, 0, 0, 0]));
    facts.push(with(&[(6 << 5) | TIP, 1, 2, 3]));
    facts.push(with(&[
        0x02, 0x82, 0x02, 0x82, 0x02, 0x82, 0x02, 0x82, 0x02, 0x82, 0x02, 0x82, 0x02, 0x82, 0x02,
        0x83,
    ]));
    facts.push(with(&[0x02, 0x55]));
    facts.push(with(&[0x02, 0xa3, 0, 0, 0, 0, 0, 0]));
    facts.push(with(&[0x02, 0xa3, 1, 0, 0, 0, 0, 0]));
    facts.push(with(&[0x99, 0x40]));
    facts.push(with(&[0x99, 0x04]));
    facts.push(with(&[0x02, 0x03, 9, 1]));
    facts.push(with(&[0x02, 0x73, 0, 0, 1, 0, 0]));
    facts.push(with(&[0x05]));
    // A CYC longer than 64 bits.
    let mut cyc = vec![0b111];
    cyc.extend(std::iter::repeat_n(0xff, 9));
    cyc.push(0xfe);
    facts.push(with(&cyc));
    facts.push(with(&[0b111]));
    for n in 1..PSB_BYTES.len() {
        facts.push(pairs.decode_packets(&PSB_BYTES[..n]));
    }
    facts.push(PtDecoder::sync(&[1, 2, 3]).unwrap_err());
    let mut junk = vec![0x77, 0x13];
    junk.extend_from_slice(&PSB_BYTES);
    let d = PtDecoder::sync(&junk).unwrap();
    facts.count(d.offset());
    pairs.finish(&mut facts);
});

observe!(arbitrary_bytes_never_panic, facts, {
    facts.bytes(b"IPT");
    let pairs = Pairs::default();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    for len in 0..400usize {
        let mut v = PSB_BYTES.to_vec();
        for _ in 0..len % 64 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            v.push(state as u8);
        }
        let _ = pairs.decode_packets(&v);
        let _ = PtDecoder::sync(&v).map(|d| d.count());
    }
    pairs.finish(&mut facts);
});

/// The program, at 0x401000 (hand-assembled x86-64):
///
/// ```text
/// 401000: 31 c0             xor  eax, eax
/// 401002: ff c0             inc  eax          ; loop:
/// 401004: 83 f8 03          cmp  eax, 3
/// 401007: 75 f9             jne  401002
/// 401009: e8 0a 00 00 00    call 401018
/// 40100e: ff e3             jmp  rbx
/// 401010: 90 ...            (padding)
/// 401018: 48 83 c0 01       add  rax, 1
/// 40101c: c3                ret
/// 401020: 74 02             je   401024
/// 401022: 90                nop
/// 401023: 90                nop
/// 401024: ff e0             jmp  rax
/// ```
const BASE: u64 = 0x401000;
fn program() -> Vec<u8> {
    let mut code = vec![0x90u8; 0x26];
    code[0x00..0x02].copy_from_slice(&[0x31, 0xc0]);
    code[0x02..0x04].copy_from_slice(&[0xff, 0xc0]);
    code[0x04..0x07].copy_from_slice(&[0x83, 0xf8, 0x03]);
    code[0x07..0x09].copy_from_slice(&[0x75, 0xf9]);
    code[0x09..0x0e].copy_from_slice(&[0xe8, 0x0a, 0, 0, 0]);
    code[0x0e..0x10].copy_from_slice(&[0xff, 0xe3]);
    code[0x18..0x1c].copy_from_slice(&[0x48, 0x83, 0xc0, 0x01]);
    code[0x1c] = 0xc3;
    code[0x20..0x22].copy_from_slice(&[0x74, 0x02]);
    code[0x24..0x26].copy_from_slice(&[0xff, 0xe0]);
    code
}

fn summary(trace: &vesper_chrono::ipt_flow::FlowTrace) -> Vec<(u64, Option<u64>, BranchKind)> {
    trace
        .branches
        .iter()
        .map(|b| (b.from, b.to, b.kind))
        .collect()
}

observe!(reconstructs_branches_over_a_code_image, facts, {
    let pairs = Pairs::default();
    let code = program();
    let image = CodeImage::single(BASE, &code);
    let mut e = Enc::default();
    e.psb()
        .mode_exec(true, false)
        .psbend()
        .ip(PGE, 6, BASE)
        .tsc(100)
        // jne taken, taken, not taken; then the compressed ret.
        .tnt(&[true, true, false, true])
        .ip(TIP, 1, 0x1020)
        .tsc(200)
        .tnt(&[false])
        .ip(PGD, 0, 0)
        .tsc(300);
    let packets = pairs.decode_packets(&e.bytes()).unwrap();
    let trace = pairs
        .reconstruct(&packets, &image, FlowLimits::default())
        .unwrap();
    facts.push(summary(&trace));
    // xor + 3*(inc,cmp,jne) + call + add + ret + jmp rbx + je + nop + nop + jmp rax
    facts.count(trace.instructions);
    // TSC intervals: everything before the TSC 200 packet lies in [100, 200).
    let b = &trace.branches;
    facts.push((b[1].tsc_lo, b[1].tsc_hi));
    facts.push((b[6].tsc_lo, b[6].tsc_hi));
    facts.push((b[7].tsc_lo, b[7].tsc_hi));
    facts.push(b[0].tsc_lo);
    pairs.finish(&mut facts);
});

observe!(uncompressed_return_async_event_and_overflow, facts, {
    let pairs = Pairs::default();
    let code = program();
    let image = CodeImage::single(BASE, &code);
    let mut e = Enc::default();
    e.psb()
        .psbend()
        .ip(PGE, 6, BASE)
        .long_tnt(&[true, true, false])
        // The return is answered by a TIP (return compression disabled).
        .ip(TIP, 1, 0x100e)
        // An interrupt arrives at the jmp rbx: FUP(source), TIP(handler).
        .ip(FUP, 1, 0x100e)
        .ip(TIP, 1, 0x1020)
        // Overflow: flow is lost, resumes at the next FUP.
        .ovf()
        .ip(FUP, 1, 0x1022)
        .ip(PGD, 0, 0);
    let packets = pairs.decode_packets(&e.bytes()).unwrap();
    let trace = pairs
        .reconstruct(&packets, &image, FlowLimits::default())
        .unwrap();
    let s = summary(&trace);
    facts.push(s[5]);
    facts.push(s[6]);
    facts.count(trace.overflows);
    // After the OVF, flow resumed at 0x401022: nop, nop, jmp rax -> PGD.
    facts.push(*s.last().unwrap());
    pairs.finish(&mut facts);
});

observe!(psb_plus_resynchronises_and_detects_desync, facts, {
    let pairs = Pairs::default();
    let code = program();
    let image = CodeImage::single(BASE, &code);
    let mut e = Enc::default();
    e.psb()
        .psbend()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true])
        // A periodic PSB+ restating the current IP (the jmp rbx).
        .psb()
        .ip(FUP, 6, 0x40100e)
        .tsc(5)
        .psbend()
        .ip(TIP, 6, 0x401020);
    let packets = pairs.decode_packets(&e.bytes()).unwrap();
    let trace = pairs
        .reconstruct(&packets, &image, FlowLimits::default())
        .unwrap();
    facts.push(trace.branches.last().unwrap().to);
    // The packets end at je: reconstruction stops there.
    facts.push(trace.stopped_at);

    let mut e = Enc::default();
    e.psb()
        .psbend()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true])
        .psb()
        .ip(FUP, 6, 0x401000)
        .psbend();
    let packets = pairs.decode_packets(&e.bytes()).unwrap();
    facts.push(pairs.reconstruct(&packets, &image, FlowLimits::default()));
    pairs.finish(&mut facts);
});

observe!(trace_and_image_mismatches_are_typed_errors, facts, {
    let pairs = Pairs::default();
    let code = program();
    let image = CodeImage::single(BASE, &code);
    let run = |e: &Enc| {
        pairs.reconstruct(
            &pairs.decode_packets(&e.0).unwrap(),
            &image,
            FlowLimits::default(),
        )
    };

    // A TIP where the conditional branch needs a TNT bit.
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, BASE).ip(TIP, 6, BASE);
    facts.push(run(&e));

    // A TNT where the indirect jump needs a TIP.
    let mut e = Enc::default();
    e.psb()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true])
        .tnt(&[true]);
    facts.push(run(&e));

    // A not-taken bit for a compressed return.
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, BASE).tnt(&[true, true, false, false]);
    facts.push(run(&e));

    // Execution leaving the image.
    let mut e = Enc::default();
    e.psb()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true])
        .ip(TIP, 6, 0x500000);
    facts.push(run(&e));

    // Leftover TNT bits: the trace took more branches than the code has.
    let mut e = Enc::default();
    e.psb()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true, true]);
    facts.push(run(&e));

    // A suppressed TIP where a target is needed.
    let mut e = Enc::default();
    e.psb()
        .ip(PGE, 6, BASE)
        .tnt(&[true, true, false, true])
        .ip(TIP, 0, 0);
    facts.push(run(&e));

    // Undecodable bytes.
    let bad = [0x0f, 0x0b, 0xff, 0xff];
    let image2 = CodeImage::single(0x1000, &bad[2..]);
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, 0x1000);
    facts.push(pairs.reconstruct(
        &pairs.decode_packets(&e.0).unwrap(),
        &image2,
        FlowLimits::default(),
    ));

    // A self-loop `jmp $` exhausts the instruction budget.
    let spin = [0xeb, 0xfe];
    let image3 = CodeImage::single(0x2000, &spin);
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, 0x2000);
    facts.push(pairs.reconstruct(
        &pairs.decode_packets(&e.0).unwrap(),
        &image3,
        FlowLimits {
            max_instructions: 1000,
            ..FlowLimits::default()
        },
    ));

    // TSX is rejected.
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, BASE).mode_tsx(true, false);
    facts.push(run(&e));

    // Overlapping segments are rejected.
    let mut image4 = CodeImage::new();
    image4.add(0x1000, &code).unwrap();
    facts.flag(image4.add(0x1010, &code).is_err());
    facts.flag(image4.add(u64::MAX - 2, &code).is_err());
    pairs.finish(&mut facts);
});

observe!(
    psb_plus_after_straight_line_code_walks_to_the_sync_ip,
    facts,
    {
        let pairs = Pairs::default();
        let code = program();
        let image = CodeImage::single(BASE, &code);
        let mut e = Enc::default();
        // Enabled at the first nop; a periodic PSB+ names the jmp rax two nops
        // later, with no packet for the straight-line code between.
        e.psb()
            .psbend()
            .ip(PGE, 6, 0x401022)
            .psb()
            .ip(FUP, 6, 0x401024)
            .psbend()
            .ip(TIP, 6, BASE);
        let trace = pairs
            .reconstruct(
                &pairs.decode_packets(&e.0).unwrap(),
                &image,
                FlowLimits::default(),
            )
            .unwrap();
        facts.push(trace.branches[1].kind);
        facts.count(trace.branches[1].from);
        pairs.finish(&mut facts);
    }
);

observe!(instructions_straddling_adjacent_segments_decode, facts, {
    let pairs = Pairs::default();
    // jmp rel32 to 0x3010 split across two adjacent segments.
    let a = [0x90, 0xe9];
    let b = [0x0a, 0x00, 0x00, 0x00, 0x90];
    let mut image = CodeImage::new();
    image.add(0x3000, &a).unwrap();
    image.add(0x3002, &b).unwrap();
    let target = [0xff, 0xe0]; // jmp rax
    image.add(0x3010, &target).unwrap();
    let mut e = Enc::default();
    e.psb().ip(PGE, 6, 0x3000).ip(PGD, 0, 0);
    let trace = pairs
        .reconstruct(
            &pairs.decode_packets(&e.0).unwrap(),
            &image,
            FlowLimits::default(),
        )
        .unwrap();
    facts.push(trace.branches[1].kind);
    facts.push(trace.branches[1].to);
    pairs.finish(&mut facts);
});

observe!(
    zero_call_depth_disables_return_compression_storage,
    facts,
    {
        let pairs = Pairs::default();
        let code = program();
        let image = CodeImage::single(BASE, &code);
        let limits = FlowLimits {
            max_call_depth: 0,
            ..FlowLimits::default()
        };
        // A compressed return then has no stack entry: a typed error, no panic.
        let mut e = Enc::default();
        e.psb().ip(PGE, 6, BASE).tnt(&[true, true, false, true]);
        facts.push(pairs.reconstruct(&pairs.decode_packets(&e.0).unwrap(), &image, limits));
        // An uncompressed return works.
        let mut e = Enc::default();
        e.psb()
            .ip(PGE, 6, BASE)
            .tnt(&[true, true, false])
            .ip(TIP, 6, 0x40100e)
            .ip(TIP, 6, 0x401020);
        facts.flag(
            pairs
                .reconstruct(&pairs.decode_packets(&e.0).unwrap(), &image, limits)
                .is_ok(),
        );
        pairs.finish(&mut facts);
    }
);

observe!(
    packetless_branches_keep_a_conservative_lower_timestamp,
    facts,
    {
        let pairs = Pairs::default();
        let code = program();
        let image = CodeImage::single(BASE, &code);
        let mut e = Enc::default();
        // The TSC sits between the jne TNT and the compressed-ret TNT; the
        // direct call between them may have run before it.
        e.psb()
            .ip(PGE, 6, BASE)
            .tsc(100)
            .tnt(&[true, true, false])
            .tsc(500)
            .tnt(&[true])
            .tsc(900);
        let trace = pairs
            .reconstruct(
                &pairs.decode_packets(&e.0).unwrap(),
                &image,
                FlowLimits::default(),
            )
            .unwrap();
        let call = trace
            .branches
            .iter()
            .find(|b| b.kind == BranchKind::DirectCall)
            .unwrap();
        facts.push(call.tsc_lo);
        facts.count(call.tsc_hi.unwrap());
        pairs.finish(&mut facts);
    }
);

observe!(
    sync_fup_and_matching_enable_refer_to_the_same_first_instruction,
    facts,
    {
        let pairs = Pairs::default();
        let code = [0x75, 0, 0xff, 0xe0]; // jne next, jmp rax
        let image = CodeImage::single(BASE, &code);
        let walk = |stream: &Enc| {
            pairs.reconstruct(
                &pairs.decode_packets(&stream.0).unwrap(),
                &image,
                FlowLimits::default(),
            )
        };
        let mut e = Enc::default();
        e.psb()
            .ip(FUP, 6, BASE)
            .tsc(40)
            .psbend()
            .pad()
            .tsc(50)
            .ip(PGE, 6, BASE)
            .tnt(&[false])
            .ip(PGD, 0, 0);
        let flow = walk(&e).unwrap();
        facts.count(flow.instructions);
        facts.count(flow.branches[0].packet_index);
        facts.push(flow.branches[0].tsc_lo);
        facts.push(summary(&flow));

        let mut without_enable = Enc::default();
        without_enable
            .psb()
            .ip(FUP, 6, BASE)
            .psbend()
            .tnt(&[false])
            .ip(PGD, 0, 0);
        facts.push(summary(&walk(&without_enable).unwrap()));
        facts.push(&summary(&flow)[1..]);

        // Only merge when PSBEND separates the packets and both IPs agree.
        for (end_sync, address) in [(false, BASE), (true, BASE + 2)] {
            let mut wrong = Enc::default();
            wrong.psb().ip(FUP, 6, BASE);
            if end_sync {
                wrong.psbend();
            }
            wrong.ip(PGE, 6, address);
            facts.push(walk(&wrong));
        }
        pairs.finish(&mut facts);
    }
);

// LLDB test/API/commands/trace/intelpt-trace at llvmorg-20.1.8. Read the
// executable as a mapped code image only. Never launch it.
observe!(
    #[ignore = "set VESPER_LLDB_INTELPT to the llvmorg-20.1.8 intelpt-trace fixture directory"]
    replay_recorded_intel_pt,
    facts,
    {
        let pairs = Pairs::default();
        let root = std::path::PathBuf::from(std::env::var_os("VESPER_LLDB_INTELPT").unwrap());
        let trace = std::fs::read(root.join("3842849.trace")).unwrap();
        let executable = std::fs::read(root.join("a.out")).unwrap();
        facts.bytes(blake3::hash(&trace).to_hex().as_bytes());
        facts.bytes(blake3::hash(&executable).to_hex().as_bytes());
        let packets = vesper_chrono::trace::decode_packets(&trace, true).unwrap();
        pairs.record(
            &packets,
            PtDecoder::sync(&trace)
                .unwrap()
                .collect::<Result<Vec<_>, _>>()
                .unwrap(),
        );
        const LOAD_ADDRESS: u64 = 0x400000;
        let image = CodeImage::single(LOAD_ADDRESS, &executable);
        let flow = pairs
            .reconstruct(&packets, &image, FlowLimits::default())
            .unwrap();
        // LLDB's TestTraceDumpInstructions.py lists the initial instruction,
        // the resumed setup and four iterations before the final fallthrough.

        facts.push(summary(&flow));
        facts.count(flow.instructions);
        facts.push(flow.stopped_at);
        facts.count(flow.overflows);
        pairs.finish(&mut facts);
    }
);
