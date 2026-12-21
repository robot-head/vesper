//! Encode and decode the fixture streams. The Vesper consumer checks field
//! boundaries, byte order, typed short-buffer errors and mitigation decisions.
#![cfg(feature = "vesper-port")]

pub mod verdict;
use verdict::observe;
use vesper_ebpf::wire::{EthIpv4TcpWire, SynDropAlertWire, WireError, WireFrame};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        for b in &mut out {
            *b = self.next() as u8;
        }
        out
    }
}

fn frame(r: &mut Rng) -> EthIpv4TcpWire {
    let (dst_mac, src_mac) = (r.bytes::<6>(), r.bytes::<6>());
    let w = [r.next(), r.next(), r.next(), r.next()];
    EthIpv4TcpWire {
        dst_mac,
        src_mac,
        ether_type: w[0] as u16,
        ver_ihl: (w[0] >> 16) as u8,
        tos: (w[0] >> 24) as u8,
        total_len: (w[0] >> 32) as u16,
        ident: (w[0] >> 48) as u16,
        frag_off: w[1] as u16,
        ttl: (w[1] >> 16) as u8,
        proto: (w[1] >> 24) as u8,
        ip_checksum: (w[1] >> 32) as u16,
        src_ipv4: w[2] as u32,
        dst_ipv4: (w[2] >> 32) as u32,
        src_port: (w[1] >> 48) as u16,
        dst_port: w[3] as u16,
        seq_num: (w[3] >> 16) as u32,
        ack_num: (w[3] >> 32) as u32 ^ w[0] as u32,
        data_offset_flags: (w[3] >> 48) as u16,
        window_size: (w[2] >> 8) as u16,
        tcp_checksum: (w[2] >> 40) as u16,
        urgent_ptr: (w[1] >> 8) as u16,
    }
}

impl verdict::Trace {
    fn frame_fields(&mut self, item: &EthIpv4TcpWire) {
        self.bytes(&item.dst_mac);
        self.bytes(&item.src_mac);
        self.count(item.ether_type);
        self.count(item.ver_ihl);
        self.count(item.tos);
        self.count(item.total_len);
        self.count(item.ident);
        self.count(item.frag_off);
        self.count(item.ttl);
        self.count(item.proto);
        self.count(item.ip_checksum);
        self.count(item.src_ipv4);
        self.count(item.dst_ipv4);
        self.count(item.src_port);
        self.count(item.dst_port);
        self.count(item.seq_num);
        self.count(item.ack_num);
        self.count(item.data_offset_flags);
        self.count(item.window_size);
        self.count(item.tcp_checksum);
        self.count(item.urgent_ptr);
    }
    fn alert_fields(&mut self, item: &SynDropAlertWire) {
        self.count(item.src_ipv4);
        self.count(item.dst_port);
        self.count(item.tcp_flags);
        self.num(item.observed_pps);
    }
    fn decoded<T>(&mut self, result: Result<T, WireError>, fields: fn(&mut Self, &T)) {
        self.flag(result.is_ok());
        match result {
            Ok(item) => fields(self, &item),
            Err(WireError::Short { need, got }) => {
                self.count(need);
                self.count(got);
            }
        }
    }
    fn optional_count(&mut self, value: Option<u64>) {
        self.flag(value.is_some());
        if let Some(count) = value {
            self.num(count);
        }
    }
}

observe!(frames_encode_and_decode_like_rust, facts, {
    let mut r = Rng(0x2183_eb9f_0000_0001);
    facts.count(EthIpv4TcpWire::SIZE);
    for _ in 0..20_000 {
        let source = frame(&mut r);
        let bytes = source.encode();
        facts.bytes(&bytes);
        facts.frame_fields(&source);
        facts.decoded(EthIpv4TcpWire::decode(&bytes), verdict::Trace::frame_fields);
    }
});

observe!(alerts_encode_and_decode_like_rust, facts, {
    let mut r = Rng(0x2183_eb9f_0000_0002);
    facts.count(SynDropAlertWire::SIZE);
    for _ in 0..20_000 {
        let (a, b) = (r.next(), r.next());
        let port = SynDropAlertWire {
            src_ipv4: a as u32,
            dst_port: (a >> 32) as u16,
            tcp_flags: (a >> 48) as u16,
            observed_pps: b,
        };
        let bytes = port.encode();
        facts.bytes(&bytes);
        facts.alert_fields(&port);
        facts.decoded(
            SynDropAlertWire::decode(&bytes),
            verdict::Trace::alert_fields,
        );
    }
});

observe!(every_length_and_random_bytes_decode_like_rust, facts, {
    let mut r = Rng(0x2183_eb9f_0000_0003);
    for _ in 0..2_000 {
        let bytes: Vec<u8> = (0..80).map(|_| r.next() as u8).collect();
        facts.bytes(&bytes);
        for len in 0..=EthIpv4TcpWire::SIZE + 1 {
            facts.decoded(
                EthIpv4TcpWire::decode(&bytes[..len]),
                verdict::Trace::frame_fields,
            );
        }
        for len in 0..=SynDropAlertWire::SIZE + 1 {
            facts.decoded(
                SynDropAlertWire::decode(&bytes[..len]),
                verdict::Trace::alert_fields,
            );
        }
    }
});

observe!(reference_decisions_match_rust, facts, {
    use vesper_ebpf::mitigator::reference_decision;

    let mut r = Rng(0x2230_eb9f_0000_0004);
    for _ in 0..50_000 {
        let frame = frame(&mut r);
        let mut pkt = frame.encode();
        let x = r.next();
        if !x.is_multiple_of(4) {
            pkt[12] = 0x08;
            pkt[13] = 0x00;
            pkt[23] = 6;
            pkt[14] = 0x40 | if x % 8 == 1 { (x >> 8) as u8 & 0x0f } else { 5 };
        }
        let extra = (x >> 16) as usize % 70;
        pkt.extend((0..extra).map(|_| r.next() as u8));
        if (x >> 24).is_multiple_of(10) {
            pkt.truncate((x >> 32) as usize % 80);
        }
        let prior = match (x >> 40) % 3 {
            0 => None,
            1 => Some((x >> 44) % 8),
            _ => Some(u64::MAX - (x >> 60)),
        };
        let threshold = (x >> 48) % 6;
        let port = reference_decision(&pkt, prior, threshold);
        facts.bytes(&pkt);
        facts.optional_count(prior);
        facts.num(threshold);
        facts.num(port.0 as u64);
        facts.optional_count(port.1);
    }
});
