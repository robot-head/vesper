//! RFC 9293 §3.10 transitions driven by a scripted peer, plus RFC 5961
//! challenge-ACK cases. Every reply is parsed back from the wire bytes the
//! endpoint produced.

pub mod observations;

#[path = "../common/mod.rs"]
mod common;
use common::*;
use vesper_warp_tcp::conn::{CloseReason, Config, Event, SendView};
use vesper_warp_tcp::wire::{self, HeaderFields, Timestamps};
use vesper_warp_tcp::{
    Connection, Flags, IpPair, NewReno, Segment, Seq, State, TcpError, TcpOptions,
};

const MAX_TX_BURST: usize = 100;
const LOCAL: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 9];
const LPORT: u16 = 80;
const PPORT: u16 = 40000;
const PEER_ISS: u32 = 0xffff_ff00; // wraps during the tests

#[derive(Debug, Clone)]
struct Out {
    seq: u32,
    ack: u32,
    flags: Flags,
    #[allow(dead_code)]
    window: u16,
    payload: Vec<u8>,
    opts: TcpOptions,
    sport: u16,
    dport: u16,
}

impl Out {
    fn has(&self, f: Flags) -> bool {
        self.flags.contains(f)
    }
}

struct T {
    c: Connection<NewReno>,
    ring: Vec<u8>,
    now: u64,
    send: Vec<u8>,
    /// Peer's next sequence number.
    pseq: u32,
    /// Peer's view of our next sequence number (what it acknowledges).
    pack: u32,
    peer_ts: Option<Timestamps>,
}

fn ips_in() -> IpPair {
    IpPair::V4 {
        src: PEER,
        dst: LOCAL,
    }
}

fn build(
    seq: u32,
    ack: u32,
    flags: Flags,
    window: u16,
    opts: &TcpOptions,
    payload: &[u8],
) -> Vec<u8> {
    let mut buf = vec![0u8; 60 + payload.len()];
    let h = HeaderFields {
        src_port: PPORT,
        dst_port: LPORT,
        seq: Seq(seq),
        ack: Seq(ack),
        flags,
        window,
        urgent: 0,
    };
    let hl = wire::write_header(&mut buf, &h, opts).unwrap();
    buf[hl..hl + payload.len()].copy_from_slice(payload);
    buf.truncate(hl + payload.len());
    wire::fill_checksum(ips_in(), &mut buf).unwrap();
    buf
}

fn quiet_cfg() -> Config {
    let mut c = cfg(LPORT);
    c.delayed_ack_ns = 0;
    c.recv_buffer = 4096;
    c
}

impl T {
    fn with(cfg: Config) -> T {
        let ring = vec![0; cfg.recv_buffer as usize];
        T {
            c: Connection::new(cfg).unwrap(),
            ring,
            now: 0,
            send: Vec::new(),
            pseq: PEER_ISS,
            pack: 0,
            peer_ts: None,
        }
    }

    fn rx(
        &mut self,
        seq: u32,
        ack: u32,
        flags: Flags,
        payload: &[u8],
    ) -> Result<(Vec<u8>, bool), TcpError> {
        let mut opts = TcpOptions::default();
        if let Some(ts) = self.peer_ts {
            opts.timestamps = Some(ts);
        }
        self.rx_opts(seq, ack, flags, 1000, &opts, payload)
    }

    fn rx_opts(
        &mut self,
        seq: u32,
        ack: u32,
        flags: Flags,
        window: u16,
        opts: &TcpOptions,
        payload: &[u8],
    ) -> Result<(Vec<u8>, bool), TcpError> {
        let bytes = build(seq, ack, flags, window, opts, payload);
        let r = self
            .c
            .on_segment(self.now, ips_in(), &bytes, &mut self.ring)?;
        let mut v = Vec::new();
        for ch in r.chunks() {
            v.extend_from_slice(ch);
        }
        Ok((v, r.fin))
    }

    fn tx(&mut self) -> Vec<Out> {
        let mut outs = Vec::new();
        let mut buf = vec![0u8; 2048];
        loop {
            let view = SendView {
                base: self.c.acked_offset().min(self.send.len() as u64),
                bytes: &[],
            };
            let base = view.base as usize;
            let view = SendView {
                base: view.base,
                bytes: &self.send[base..],
            };
            let Some(t) = self.c.poll_transmit(self.now, &view, &mut buf).unwrap() else {
                break;
            };
            let pkt = &buf[..t.len];
            wire::verify_checksum(t.ips, pkt).unwrap();
            let s = Segment::parse(pkt).unwrap();
            outs.push(Out {
                seq: s.seq.0,
                ack: s.ack.0,
                flags: s.flags,
                window: s.window,
                payload: s.payload.to_vec(),
                opts: s.options,
                sport: s.src_port,
                dport: s.dst_port,
            });
            crate::observations::ordering("tx.burst size", &outs.len(), &MAX_TX_BURST);
            if outs.len() >= MAX_TX_BURST {
                break;
            }
        }
        outs
    }

    fn one(&mut self) -> Out {
        let mut v = self.tx();
        crate::observations::sample("one.segments", &v.len());
        v.remove(0)
    }

    fn none(&mut self) {
        let v = self.tx();
        crate::observations::sample("none.silence", &v.is_empty());
    }

    fn events(&mut self) -> Vec<Event> {
        let mut v = Vec::new();
        while let Some(e) = self.c.take_event() {
            v.push(e);
        }
        v
    }

    /// Passive open through to ESTABLISHED.
    fn established_passive(cfg: Config) -> T {
        let mut t = T::with(cfg);
        t.c.listen(1000).unwrap();
        t.rx(PEER_ISS, 0, Flags::SYN, &[]).unwrap();
        let synack = t.one();
        crate::observations::sample(
            "established_passive.SYN and ACK",
            &synack.has(Flags::SYN | Flags::ACK),
        );
        t.pseq = PEER_ISS.wrapping_add(1);
        t.pack = synack.seq.wrapping_add(1);
        t.rx(t.pseq, t.pack, Flags::ACK, &[]).unwrap();
        crate::observations::pair(
            "established_passive.state",
            &t.c.state(),
            &State::Established,
        );
        t.none();
        t
    }

    fn est() -> T {
        T::established_passive(quiet_cfg())
    }

    fn ack(&mut self) -> Result<(Vec<u8>, bool), TcpError> {
        self.rx(self.pseq, self.pack, Flags::ACK, &[])
    }

    fn fin(&mut self) {
        self.rx(self.pseq, self.pack, Flags::FIN | Flags::ACK, &[])
            .unwrap();
        self.pseq = self.pseq.wrapping_add(1);
    }

    fn rst_exact(&mut self) {
        self.rx(self.pseq, 0, Flags::RST, &[]).unwrap();
    }
}

// ---------------------------------------------------------------- CLOSED

#[test]
fn closed_replies_with_rfc9293_resets() {
    crate::observations::collect("state_machine/closed_replies_with_rfc9293_resets", || {
        let mut t = T::with(quiet_cfg());
        t.rx(500, 0, Flags::SYN, b"hi").unwrap();
        let r = t.one();
        crate::observations::sample("r.has", &r.has(Flags::RST | Flags::ACK));
        crate::observations::sample("r.seq r.ack", &(r.seq, r.ack));
        crate::observations::pair("r.sport r.dport", &(r.sport, r.dport), &(LPORT, PPORT));
        t.rx(500, 777, Flags::ACK, &[]).unwrap();
        let r = t.one();
        crate::observations::pair("r.flags", &r.flags, &Flags::RST);
        crate::observations::sample("r.seq", &r.seq);
        t.rx(500, 0, Flags::RST, &[]).unwrap();
        t.none();
        crate::observations::pair("t.c.state", &t.c.state(), &State::Closed);
    })
}

// ---------------------------------------------------------------- LISTEN

#[test]
fn listen_ignores_rst_resets_ack_and_accepts_syn() {
    crate::observations::collect(
        "state_machine/listen_ignores_rst_resets_ack_and_accepts_syn",
        || {
            let mut t = T::with(quiet_cfg());
            t.c.listen(1000).unwrap();
            t.rx(1, 0, Flags::RST, &[]).unwrap();
            t.none();
            t.rx(1, 4242, Flags::ACK, &[]).unwrap();
            let r = t.one();
            crate::observations::pair("r.flags r.seq", &(r.flags, r.seq), &(Flags::RST, 4242));
            crate::observations::pair("t.c.state", &t.c.state(), &State::Listen);
            t.rx(1, 0, Flags(0), b"data").unwrap();
            t.none();
            t.rx(PEER_ISS, 0, Flags::SYN, &[]).unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::SynReceived);
            let r = t.one();
            crate::observations::sample("r.has", &r.has(Flags::SYN | Flags::ACK));
            crate::observations::sample("r.seq", &r.seq);
            crate::observations::pair("r.ack", &r.ack, &PEER_ISS.wrapping_add(1));
            crate::observations::sample("r.opts.mss", &r.opts.mss);
            crate::observations::sample("r.opts.window scale", &r.opts.window_scale);
            {
                crate::observations::sample("SACK offered", &r.opts.sack_permitted);
                crate::observations::sample("timestamps omitted", &r.opts.timestamps.is_none());
            };
        },
    )
}

#[test]
fn listen_close_goes_to_closed() {
    crate::observations::collect("state_machine/listen_close_goes_to_closed", || {
        let mut t = T::with(quiet_cfg());
        t.c.listen(0).unwrap();
        t.c.close().unwrap();
        crate::observations::pair("t.c.state", &t.c.state(), &State::Closed);
        crate::observations::pair("t.events", &t.events(), &vec![Event::Closed(None)]);
    })
}

// ---------------------------------------------------------------- SYN-RECEIVED

fn syn_received() -> (T, Out) {
    let mut t = T::with(quiet_cfg());
    t.c.listen(1000).unwrap();
    t.rx(PEER_ISS, 0, Flags::SYN, &[]).unwrap();
    let synack = t.one();
    t.pseq = PEER_ISS.wrapping_add(1);
    t.pack = synack.seq.wrapping_add(1);
    (t, synack)
}

#[test]
fn syn_received_ack_establishes() {
    crate::observations::collect("state_machine/syn_received_ack_establishes", || {
        let (mut t, _) = syn_received();
        t.ack().unwrap();
        crate::observations::pair("t.c.state", &t.c.state(), &State::Established);
        crate::observations::pair("t.events", &t.events(), &vec![Event::Connected]);
    })
}

#[test]
fn syn_received_unacceptable_ack_sends_reset() {
    crate::observations::collect(
        "state_machine/syn_received_unacceptable_ack_sends_reset",
        || {
            let (mut t, synack) = syn_received();
            // ACK of our ISS itself (not of the SYN).
            t.rx(t.pseq, synack.seq, Flags::ACK, &[]).unwrap();
            let r = t.one();
            crate::observations::pair(
                "r.flags r.seq",
                &(r.flags, r.seq),
                &(Flags::RST, synack.seq),
            );
            // ACK beyond SND.NXT.
            t.rx(t.pseq, synack.seq.wrapping_add(50), Flags::ACK, &[])
                .unwrap();
            let r = t.one();
            crate::observations::pair(
                "r.flags r.seq 2",
                &(r.flags, r.seq),
                &(Flags::RST, synack.seq.wrapping_add(50)),
            );
            crate::observations::pair("t.c.state", &t.c.state(), &State::SynReceived);
        },
    )
}

#[test]
fn syn_received_rst_returns_passive_open_to_listen() {
    crate::observations::collect(
        "state_machine/syn_received_rst_returns_passive_open_to_listen",
        || {
            let (mut t, _) = syn_received();
            t.rst_exact();
            crate::observations::pair("t.c.state", &t.c.state(), &State::Listen);
            t.none();
            t.rx(77, 0, Flags::SYN, &[]).unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::SynReceived);
        },
    )
}

#[test]
fn syn_received_duplicate_syn_resends_syn_ack_and_other_syn_is_challenged() {
    crate::observations::collect(
        "state_machine/syn_received_duplicate_syn_resends_syn_ack_and_other_syn_is_challenged",
        || {
            let (mut t, synack) = syn_received();
            t.rx(PEER_ISS, 0, Flags::SYN, &[]).unwrap();
            let r = t.one();
            crate::observations::sample("r.has", &r.has(Flags::SYN | Flags::ACK));
            crate::observations::pair("r.seq", &r.seq, &synack.seq);
            // A SYN with a different, in-window sequence number: challenge ACK.
            t.rx(t.pseq.wrapping_add(10), 0, Flags::SYN, &[]).unwrap();
            let r = t.one();
            crate::observations::pair("r.flags", &r.flags, &Flags::ACK);
            crate::observations::pair("r.ack", &r.ack, &t.pseq);
            crate::observations::sample("t.c.stats.challenge acks", &t.c.stats().challenge_acks);
            crate::observations::pair("t.c.state", &t.c.state(), &State::SynReceived);
        },
    )
}

#[test]
fn syn_received_close_queues_fin_until_established() {
    crate::observations::collect(
        "state_machine/syn_received_close_queues_fin_until_established",
        || {
            let (mut t, _) = syn_received();
            t.c.close().unwrap();
            crate::observations::pair("t.c.state", &t.c.state(), &State::SynReceived);
            t.none();
            t.ack().unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::FinWait1);
            let fin = t.one();
            crate::observations::sample("fin.has", &fin.has(Flags::FIN | Flags::ACK));
            crate::observations::pair("fin.seq", &fin.seq, &t.pack);
        },
    )
}

#[test]
fn syn_received_retransmits_syn_ack_on_timeout() {
    crate::observations::collect(
        "state_machine/syn_received_retransmits_syn_ack_on_timeout",
        || {
            let (mut t, synack) = syn_received();
            let d = t.c.poll_timeout().unwrap();
            t.now = d;
            t.c.on_timeout(d);
            let r = t.one();
            crate::observations::sample("r.has", &r.has(Flags::SYN | Flags::ACK));
            crate::observations::pair("r.seq", &r.seq, &synack.seq);
        },
    )
}

// ---------------------------------------------------------------- SYN-SENT

fn syn_sent(cfg: Config) -> (T, Out) {
    let mut t = T::with(cfg);
    t.c.connect(
        0,
        IpPair::V4 {
            src: LOCAL,
            dst: PEER,
        },
        PPORT,
        5000,
    )
    .unwrap();
    let syn = t.one();
    (t, syn)
}

#[test]
fn syn_sent_offers_options_and_completes_on_syn_ack() {
    crate::observations::collect(
        "state_machine/syn_sent_offers_options_and_completes_on_syn_ack",
        || {
            let (mut t, syn) = syn_sent(quiet_cfg());
            crate::observations::pair("syn.flags", &syn.flags, &Flags::SYN);
            crate::observations::sample("syn.seq", &syn.seq);
            crate::observations::pair(
                "syn.sport syn.dport",
                &(syn.sport, syn.dport),
                &(LPORT, PPORT),
            );
            crate::observations::sample("syn.opts.mss", &syn.opts.mss);
            crate::observations::sample("syn.opts.window scale", &syn.opts.window_scale);
            crate::observations::sample("syn.opts.sack permitted", &syn.opts.sack_permitted);
            crate::observations::sample(
                "syn.opts.timestamps.is some",
                &syn.opts.timestamps.is_some(),
            );
            let opts = TcpOptions {
                mss: Some(1400),
                window_scale: Some(3),
                sack_permitted: true,
                timestamps: Some(Timestamps {
                    val: 9,
                    ecr: syn.opts.timestamps.unwrap().val,
                }),
                ..TcpOptions::default()
            };
            t.rx_opts(PEER_ISS, 5001, Flags::SYN | Flags::ACK, 200, &opts, &[])
                .unwrap();
            crate::observations::pair("t.c.state", &t.c.state(), &State::Established);
            crate::observations::pair("t.events", &t.events(), &vec![Event::Connected]);
            crate::observations::sample("t.c.window shifts", &t.c.window_shifts());
            {
                crate::observations::sample("SACK enabled", &t.c.sack_enabled());
                crate::observations::sample("timestamps enabled", &t.c.timestamps_enabled());
            };
            crate::observations::pair("t.c.send mss", &t.c.send_mss(), &(1000 - 12));
            crate::observations::sample("t.c.send window", &t.c.send_window());
            let a = t.one();
            crate::observations::pair("a.flags", &a.flags, &Flags::ACK);
            crate::observations::pair(
                "a.seq a.ack",
                &(a.seq, a.ack),
                &(5001, PEER_ISS.wrapping_add(1)),
            );
            crate::observations::sample("a.opts.timestamps.ecr", &a.opts.timestamps.unwrap().ecr);
            // Later windows are scaled by the peer's shift.
            t.peer_ts = Some(Timestamps { val: 10, ecr: 0 });
            t.rx_opts(
                PEER_ISS.wrapping_add(1),
                5001,
                Flags::ACK,
                200,
                &TcpOptions {
                    timestamps: t.peer_ts,
                    ..TcpOptions::default()
                },
                &[],
            )
            .unwrap();
            crate::observations::pair("t.c.send window 2", &t.c.send_window(), &(200 << 3));
        },
    )
}

#[test]
fn syn_sent_bad_ack_resets_and_rst_rules() {
    crate::observations::collect(
        "state_machine/syn_sent_bad_ack_resets_and_rst_rules",
        || {
            let (mut t, syn) = syn_sent(quiet_cfg());
            // ACK not acknowledging our SYN: <SEQ=SEG.ACK><CTL=RST>.
            t.rx(PEER_ISS, syn.seq, Flags::SYN | Flags::ACK, &[])
                .unwrap();
            let r = t.one();
            crate::observations::pair("r.flags r.seq", &(r.flags, r.seq), &(Flags::RST, syn.seq));
            // RST with an unacceptable ACK is dropped without reply.
            t.rx(
                PEER_ISS,
                syn.seq.wrapping_add(9),
                Flags::RST | Flags::ACK,
                &[],
            )
            .unwrap();
            t.none();
            // RST without ACK is dropped.
            t.rx(PEER_ISS, 0, Flags::RST, &[]).unwrap();
            t.none();
            // Segment with neither SYN nor RST: dropped.
            t.rx(PEER_ISS, 0, Flags(0), &[]).unwrap();
            t.none();
            crate::observations::pair("t.c.state", &t.c.state(), &State::SynSent);
            // RST with acceptable ACK: connection refused.
            t.rx(
                PEER_ISS,
                syn.seq.wrapping_add(1),
                Flags::RST | Flags::ACK,
                &[],
            )
            .unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::Closed);
            crate::observations::pair(
                "t.c.close reason",
                &t.c.close_reason(),
                &Some(CloseReason::Refused),
            );
        },
    )
}

#[test]
fn syn_sent_close_and_syn_retransmission_limit() {
    crate::observations::collect(
        "state_machine/syn_sent_close_and_syn_retransmission_limit",
        || {
            let (mut t, _) = syn_sent(quiet_cfg());
            t.c.close().unwrap();
            crate::observations::pair("t.c.state", &t.c.state(), &State::Closed);

            let mut c = quiet_cfg();
            c.max_retransmits = 3;
            let (mut t, syn) = syn_sent(c);
            let mut last = 0;
            let mut gaps = Vec::new();
            for _ in 0..3 {
                let d = t.c.poll_timeout().unwrap();
                gaps.push(d - last);
                last = d;
                t.now = d;
                t.c.on_timeout(d);
                let r = t.one();
                crate::observations::pair(
                    "SYN retransmission",
                    &(r.flags, r.seq),
                    &(Flags::SYN, syn.seq),
                );
            }
            crate::observations::pair("gaps", &gaps, &vec![200 * MS, 400 * MS, 800 * MS]);
            let d = t.c.poll_timeout().unwrap();
            t.now = d;
            t.c.on_timeout(d);
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::Closed);
            crate::observations::pair(
                "t.c.close reason",
                &t.c.close_reason(),
                &Some(CloseReason::TimedOut),
            );
        },
    )
}

#[test]
fn syn_ack_carrying_data_and_fin() {
    crate::observations::collect("state_machine/syn_ack_carrying_data_and_fin", || {
        let (mut t, syn) = syn_sent(quiet_cfg());
        let (data, fin) = t
            .rx(
                PEER_ISS,
                syn.seq.wrapping_add(1),
                Flags::SYN | Flags::ACK | Flags::FIN,
                b"early",
            )
            .unwrap();
        crate::observations::pair("data", &data, &b"early");
        crate::observations::sample("fin", &fin);
        crate::observations::pair("t.c.state", &t.c.state(), &State::CloseWait);
        let a = t.one();
        crate::observations::pair("a.ack", &a.ack, &PEER_ISS.wrapping_add(1 + 5 + 1));
    })
}

// ---------------------------------------------------------------- simultaneous open/close

fn pump(a: &mut Connection<NewReno>, b: &mut Connection<NewReno>, now: u64) -> usize {
    let ips_ab = IpPair::V4 {
        src: LOCAL,
        dst: PEER,
    };
    let mut ra = vec![0u8; a.config().recv_buffer as usize];
    let mut rb = vec![0u8; b.config().recv_buffer as usize];
    let mut buf = vec![0u8; 2048];
    let mut total = 0;
    for _ in 0..20 {
        // Collect both sides' output first so segments cross on the wire.
        let mut from_a = Vec::new();
        while let Some(t) = a.poll_transmit(now, &SendView::EMPTY, &mut buf).unwrap() {
            from_a.push(buf[..t.len].to_vec());
        }
        let mut from_b = Vec::new();
        while let Some(t) = b.poll_transmit(now, &SendView::EMPTY, &mut buf).unwrap() {
            from_b.push(buf[..t.len].to_vec());
        }
        if from_a.is_empty() && from_b.is_empty() {
            break;
        }
        total += from_a.len() + from_b.len();
        for p in from_a {
            b.on_segment(now, ips_ab, &p, &mut rb).unwrap();
        }
        for p in from_b {
            a.on_segment(now, ips_ab.reversed(), &p, &mut ra).unwrap();
        }
    }
    total
}

fn crossing_pair() -> (Connection<NewReno>, Connection<NewReno>) {
    let mut ca = quiet_cfg();
    ca.local_port = PPORT;
    let mut cb = quiet_cfg();
    cb.local_port = LPORT;
    let mut a = Connection::new(ca).unwrap();
    let mut b = Connection::new(cb).unwrap();
    a.connect(
        0,
        IpPair::V4 {
            src: PEER,
            dst: LOCAL,
        },
        LPORT,
        100,
    )
    .unwrap();
    b.connect(
        0,
        IpPair::V4 {
            src: LOCAL,
            dst: PEER,
        },
        PPORT,
        300,
    )
    .unwrap();
    (a, b)
}

#[test]
fn simultaneous_open_then_simultaneous_close() {
    crate::observations::collect(
        "state_machine/simultaneous_open_then_simultaneous_close",
        || {
            let (mut a, mut b) = crossing_pair();
            // Fix orientation: a speaks as PEER, b as LOCAL; pump expects a→b as LOCAL→PEER,
            // so swap roles accordingly.
            let n = pump(&mut b, &mut a, 0);
            crate::observations::ordering("n", &n, &4);
            crate::observations::pair(
                "a.state b.state",
                &(a.state(), b.state()),
                &(State::Established, State::Established),
            );
            a.close().unwrap();
            b.close().unwrap();
            crate::observations::pair(
                "a.state b.state 2",
                &(a.state(), b.state()),
                &(State::FinWait1, State::FinWait1),
            );
            // Let the FINs cross, then step once more so the ACKs cross.
            let ips_ab = IpPair::V4 {
                src: LOCAL,
                dst: PEER,
            };
            let mut buf = vec![0u8; 2048];
            let mut ra = vec![0u8; 4096];
            let mut rb = vec![0u8; 4096];
            let fa = a
                .poll_transmit(1, &SendView::EMPTY, &mut buf)
                .unwrap()
                .unwrap();
            let pa = buf[..fa.len].to_vec();
            let fb = b
                .poll_transmit(1, &SendView::EMPTY, &mut buf)
                .unwrap()
                .unwrap();
            let pb = buf[..fb.len].to_vec();
            a.on_segment(1, ips_ab, &pb, &mut ra).unwrap();
            b.on_segment(1, ips_ab.reversed(), &pa, &mut rb).unwrap();
            crate::observations::pair(
                "a.state b.state 3",
                &(a.state(), b.state()),
                &(State::Closing, State::Closing),
            );
            pump(&mut b, &mut a, 2);
            crate::observations::pair(
                "a.state b.state 4",
                &(a.state(), b.state()),
                &(State::TimeWait, State::TimeWait),
            );
            let d = a.poll_timeout().unwrap();
            crate::observations::pair("d", &d, &(2 + 100 * MS));
            a.on_timeout(d);
            b.on_timeout(d);
            crate::observations::pair(
                "a.state b.state 5",
                &(a.state(), b.state()),
                &(State::Closed, State::Closed),
            );
        },
    )
}

// ---------------------------------------------------------------- ESTABLISHED and closing states

#[test]
fn passive_close_close_wait_last_ack_closed() {
    crate::observations::collect(
        "state_machine/passive_close_close_wait_last_ack_closed",
        || {
            let mut t = T::est();
            t.fin();
            crate::observations::pair("t.c.state", &t.c.state(), &State::CloseWait);
            crate::observations::pair(
                "t.events",
                &t.events(),
                &vec![Event::Connected, Event::PeerFinished],
            );
            let a = t.one();
            crate::observations::pair("a.ack", &a.ack, &t.pseq);
            t.c.close().unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::LastAck);
            let f = t.one();
            crate::observations::sample("f.has Flags FIN", &f.has(Flags::FIN));
            t.pack = t.pack.wrapping_add(1);
            t.ack().unwrap();
            crate::observations::pair("t.c.state 3", &t.c.state(), &State::Closed);
            crate::observations::sample("t.c.close reason", &t.c.close_reason());
        },
    )
}

#[test]
fn active_close_fin_wait_1_2_time_wait_closed() {
    crate::observations::collect(
        "state_machine/active_close_fin_wait_1_2_time_wait_closed",
        || {
            let mut t = T::est();
            t.c.close().unwrap();
            crate::observations::pair("t.c.state", &t.c.state(), &State::FinWait1);
            let f = t.one();
            crate::observations::sample("f.has", &f.has(Flags::FIN | Flags::ACK));
            crate::observations::sample(
                "write in FIN WAIT",
                &matches!(t.c.write(1), Err(TcpError::ConnectionClosing)),
            );
            t.pack = t.pack.wrapping_add(1);
            t.ack().unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::FinWait2);
            t.fin();
            crate::observations::pair("t.c.state 3", &t.c.state(), &State::TimeWait);
            let a = t.one();
            crate::observations::pair("a.ack", &a.ack, &t.pseq);
            // Retransmitted FIN in TIME-WAIT: ACK it and restart the 2·MSL timer.
            t.now = 50 * MS;
            t.rx(t.pseq.wrapping_sub(1), t.pack, Flags::FIN | Flags::ACK, &[])
                .unwrap();
            let a = t.one();
            crate::observations::pair("a.ack 2", &a.ack, &t.pseq);
            crate::observations::pair("t.c.poll timeout", &t.c.poll_timeout(), &Some(150 * MS));
            t.now = 150 * MS;
            t.c.on_timeout(t.now);
            crate::observations::pair("t.c.state 4", &t.c.state(), &State::Closed);
        },
    )
}

#[test]
fn fin_wait_1_fin_without_ack_goes_closing_then_time_wait() {
    crate::observations::collect(
        "state_machine/fin_wait_1_fin_without_ack_goes_closing_then_time_wait",
        || {
            let mut t = T::est();
            t.c.close().unwrap();
            t.one();
            t.fin(); // acks only up to before our FIN
            crate::observations::pair("t.c.state", &t.c.state(), &State::Closing);
            t.one();
            // A segment in CLOSING that does not ACK our FIN is ignored.
            t.ack().unwrap();
            crate::observations::pair("t.c.state 2", &t.c.state(), &State::Closing);
            t.pack = t.pack.wrapping_add(1);
            t.ack().unwrap();
            crate::observations::pair("t.c.state 3", &t.c.state(), &State::TimeWait);
        },
    )
}

#[test]
fn fin_wait_1_fin_ack_goes_straight_to_time_wait() {
    crate::observations::collect(
        "state_machine/fin_wait_1_fin_ack_goes_straight_to_time_wait",
        || {
            let mut t = T::est();
            t.c.close().unwrap();
            t.one();
            t.pack = t.pack.wrapping_add(1);
            t.fin();
            crate::observations::pair("t.c.state", &t.c.state(), &State::TimeWait);
        },
    )
}

fn in_state(target: State) -> T {
    let mut t = T::est();
    match target {
        State::Established => {}
        State::FinWait1 => {
            t.c.close().unwrap();
            t.one();
        }
        State::FinWait2 => {
            t.c.close().unwrap();
            t.one();
            t.pack = t.pack.wrapping_add(1);
            t.ack().unwrap();
        }
        State::CloseWait => {
            t.fin();
            t.one();
        }
        State::Closing => {
            t.c.close().unwrap();
            t.one();
            t.fin();
            t.one();
        }
        State::LastAck => {
            t.fin();
            t.one();
            t.c.close().unwrap();
            t.one();
        }
        State::TimeWait => {
            t.c.close().unwrap();
            t.one();
            t.pack = t.pack.wrapping_add(1);
            t.fin();
            t.one();
        }
        s => panic!("unsupported {s:?}"),
    }
    crate::observations::pair("in_state.state", &t.c.state(), &target);
    t
}

const SYNC_STATES: [State; 7] = [
    State::Established,
    State::FinWait1,
    State::FinWait2,
    State::CloseWait,
    State::Closing,
    State::LastAck,
    State::TimeWait,
];

#[test]
fn rst_with_exact_sequence_closes_every_synchronized_state() {
    crate::observations::collect(
        "state_machine/rst_with_exact_sequence_closes_every_synchronized_state",
        || {
            for s in SYNC_STATES {
                let mut t = in_state(s);
                t.rst_exact();
                crate::observations::pair("t.c.state", &t.c.state(), &State::Closed);
                let expect = match s {
                    State::Established | State::FinWait1 | State::FinWait2 | State::CloseWait => {
                        Some(CloseReason::Reset)
                    }
                    _ => None,
                };
                crate::observations::pair("t.c.close reason", &t.c.close_reason(), &expect);
                t.none();
            }
        },
    )
}

#[test]
fn rfc5961_in_window_rst_gets_challenge_ack_out_of_window_is_dropped() {
    crate::observations::collect(
        "state_machine/rfc5961_in_window_rst_gets_challenge_ack_out_of_window_is_dropped",
        || {
            for s in SYNC_STATES {
                let mut t = in_state(s);
                t.rx(t.pseq.wrapping_add(100), 0, Flags::RST, &[]).unwrap();
                crate::observations::pair("t.c.state", &t.c.state(), &s);
                let a = t.one();
                crate::observations::pair("a.flags", &a.flags, &Flags::ACK);
                crate::observations::pair("a.ack", &a.ack, &t.pseq);
                t.rx(t.pseq.wrapping_add(1 << 20), 0, Flags::RST, &[])
                    .unwrap();
                t.none();
                crate::observations::pair("t.c.state 2", &t.c.state(), &s);
            }
        },
    )
}

#[test]
fn rfc5961_syn_in_synchronized_state_gets_challenge_ack() {
    crate::observations::collect(
        "state_machine/rfc5961_syn_in_synchronized_state_gets_challenge_ack",
        || {
            for s in SYNC_STATES {
                let mut t = in_state(s);
                for seq in [t.pseq, t.pseq.wrapping_add(7), t.pseq.wrapping_sub(5000)] {
                    t.rx(seq, 0, Flags::SYN, &[]).unwrap();
                    let a = t.one();
                    crate::observations::pair("a.flags", &a.flags, &Flags::ACK);
                    crate::observations::pair("a.ack", &a.ack, &t.pseq);
                    crate::observations::pair("t.c.state", &t.c.state(), &s);
                }
            }
        },
    )
}

#[test]
fn rfc5961_ack_validation() {
    crate::observations::collect("state_machine/rfc5961_ack_validation", || {
        let mut t = T::est();
        // ACK beyond SND.NXT: send ACK, drop the segment (data not delivered).
        let (d, _) = t
            .rx(t.pseq, t.pack.wrapping_add(10), Flags::ACK, b"zz")
            .unwrap();
        crate::observations::sample("d.is empty", &d.is_empty());
        let a = t.one();
        crate::observations::pair("a.ack", &a.ack, &t.pseq);
        // ACK older than SND.UNA - MAX.SND.WND: challenge ACK, drop.
        let (d, _) = t
            .rx(t.pseq, t.pack.wrapping_sub(100_000), Flags::ACK, b"zz")
            .unwrap();
        crate::observations::sample("d.is empty 2", &d.is_empty());
        t.one();
        crate::observations::sample("t.c.stats.challenge acks", &t.c.stats().challenge_acks);
        // An old but plausible ACK is accepted as a duplicate.
        let (d, _) = t
            .rx(t.pseq, t.pack.wrapping_sub(10), Flags::ACK, b"ok")
            .unwrap();
        crate::observations::pair("d", &d, &b"ok");
    })
}

#[test]
fn rfc5961_challenge_ack_rate_limit() {
    crate::observations::collect("state_machine/rfc5961_challenge_ack_rate_limit", || {
        let mut c = quiet_cfg();
        c.challenge_ack_limit = 3;
        let mut t = T::established_passive(c);
        for _ in 0..10 {
            t.rx(t.pseq.wrapping_add(5), 0, Flags::RST, &[]).unwrap();
            t.tx();
        }
        let s = t.c.stats();
        crate::observations::sample(
            "s.challenge acks s.challenge acks suppressed",
            &(s.challenge_acks, s.challenge_acks_suppressed),
        );
        t.now = 1_000 * MS;
        t.rx(t.pseq.wrapping_add(5), 0, Flags::RST, &[]).unwrap();
        crate::observations::pair("t.one.flags", &t.one().flags, &Flags::ACK);
        crate::observations::sample("t.c.stats.challenge acks", &t.c.stats().challenge_acks);
    })
}

#[test]
fn unacceptable_segments_get_acks() {
    crate::observations::collect("state_machine/unacceptable_segments_get_acks", || {
        let mut t = T::est();
        // Entirely old data.
        t.rx(t.pseq.wrapping_sub(10), t.pack, Flags::ACK, b"old")
            .unwrap();
        crate::observations::pair("t.one.ack", &t.one().ack, &t.pseq);
        // Beyond the window.
        t.rx(t.pseq.wrapping_add(10_000), t.pack, Flags::ACK, b"far")
            .unwrap();
        crate::observations::pair("t.one.ack 2", &t.one().ack, &t.pseq);
        // Overlapping old+new: only the new part is delivered.
        let (d, _) = t.rx(t.pseq, t.pack, Flags::ACK, b"abc").unwrap();
        crate::observations::pair("d", &d, &b"abc");
        let (d, _) = t
            .rx(t.pseq.wrapping_add(1), t.pack, Flags::ACK, b"bcnew")
            .unwrap();
        crate::observations::pair("d 2", &d, &b"new");
    })
}

#[test]
fn in_order_payload_is_borrowed_from_the_segment_and_ooo_from_the_ring() {
    crate::observations::collect(
        "state_machine/in_order_payload_is_borrowed_from_the_segment_and_ooo_from_the_ring",
        || {
            let mut t = T::est();
            let seg = build(
                t.pseq,
                t.pack,
                Flags::ACK,
                1000,
                &TcpOptions::default(),
                b"hello",
            );
            let r = t.c.on_segment(0, ips_in(), &seg, &mut t.ring).unwrap();
            let ch: Vec<&[u8]> = r.chunks().collect();
            crate::observations::pair("ch", &ch, &vec![&b"hello"[..]]);
            let seg_range = seg.as_ptr_range();
            crate::observations::sample(
                "payload aliases segment",
                &seg_range.contains(&ch[0].as_ptr()),
            );
            t.pseq = t.pseq.wrapping_add(5);
            t.one();
            // Out of order, then fill the gap.
            let later = build(
                t.pseq.wrapping_add(3),
                t.pack,
                Flags::ACK,
                1000,
                &TcpOptions::default(),
                b"def",
            );
            let r = t.c.on_segment(0, ips_in(), &later, &mut t.ring).unwrap();
            crate::observations::sample("r.is empty", &r.is_empty());
            crate::observations::sample("t.c.ooo ranges", &t.c.ooo_ranges());
            let dup = t.one();
            crate::observations::pair("dup.ack", &dup.ack, &t.pseq);
            let gap = build(
                t.pseq,
                t.pack,
                Flags::ACK,
                1000,
                &TcpOptions::default(),
                b"abc",
            );
            let ring_range = t.ring.as_ptr_range();
            let r = t.c.on_segment(0, ips_in(), &gap, &mut t.ring).unwrap();
            let ch: Vec<&[u8]> = r.chunks().collect();
            crate::observations::pair("ch 2", &ch, &vec![&b"abc"[..], &b"def"[..]]);
            crate::observations::sample(
                "gap aliases segment",
                &gap.as_ptr_range().contains(&ch[0].as_ptr()),
            );
            crate::observations::sample(
                "reassembly aliases ring",
                &ring_range.contains(&ch[1].as_ptr()),
            );
            crate::observations::sample("t.c.ooo ranges 2", &t.c.ooo_ranges());
            crate::observations::sample("t.c.unread", &t.c.unread());
            crate::observations::sample(
                "excess release rejected",
                &matches!(t.c.recv_release(12), Err(TcpError::ReleaseExceedsUnread)),
            );
            t.c.recv_release(11).unwrap();
        },
    )
}

#[test]
fn out_of_order_fin_waits_for_the_gap() {
    crate::observations::collect("state_machine/out_of_order_fin_waits_for_the_gap", || {
        let mut t = T::est();
        let (d, fin) = t
            .rx(
                t.pseq.wrapping_add(2),
                t.pack,
                Flags::ACK | Flags::FIN,
                b"cd",
            )
            .unwrap();
        {
            crate::observations::sample("empty payload", &d.is_empty());
            crate::observations::sample("FIN", &fin);
        };
        crate::observations::pair("t.c.state", &t.c.state(), &State::Established);
        let (d, fin) = t.rx(t.pseq, t.pack, Flags::ACK, b"ab").unwrap();
        crate::observations::pair("d", &d, &b"abcd");
        crate::observations::sample("fin", &fin);
        crate::observations::pair("t.c.state 2", &t.c.state(), &State::CloseWait);
    })
}

#[test]
fn bounded_out_of_order_table() {
    crate::observations::collect("state_machine/bounded_out_of_order_table", || {
        let mut c = quiet_cfg();
        c.max_ooo_ranges = 2;
        let mut t = T::established_passive(c);
        for k in 1..=4u32 {
            t.rx(t.pseq.wrapping_add(k * 10), t.pack, Flags::ACK, b"x")
                .unwrap();
        }
        crate::observations::sample("t.c.ooo ranges", &t.c.ooo_ranges());
        crate::observations::sample("t.c.stats.ooo dropped", &t.c.stats().ooo_dropped);
        // Adjacent data merges into an existing range even when full.
        t.rx(t.pseq.wrapping_add(11), t.pack, Flags::ACK, b"y")
            .unwrap();
        crate::observations::sample("t.c.ooo ranges 2", &t.c.ooo_ranges());
        crate::observations::sample("t.c.stats.ooo dropped 2", &t.c.stats().ooo_dropped);
    })
}

#[test]
fn receiver_advertises_sack_blocks_most_recent_first() {
    crate::observations::collect(
        "state_machine/receiver_advertises_sack_blocks_most_recent_first",
        || {
            let mut t = T::with(quiet_cfg());
            t.c.listen(1000).unwrap();
            let syn_opts = TcpOptions {
                sack_permitted: true,
                ..TcpOptions::default()
            };
            t.rx_opts(PEER_ISS, 0, Flags::SYN, 1000, &syn_opts, &[])
                .unwrap();
            let synack = t.one();
            crate::observations::sample("synack.opts.sack permitted", &synack.opts.sack_permitted);
            t.pseq = PEER_ISS.wrapping_add(1);
            t.pack = synack.seq.wrapping_add(1);
            t.ack().unwrap();
            for k in [10u32, 30, 20] {
                t.rx(t.pseq.wrapping_add(k), t.pack, Flags::ACK, b"zz")
                    .unwrap();
            }
            let mut outs = t.tx();
            let last = outs.pop().unwrap();
            let blocks = last.opts.sack();
            crate::observations::sample("blocks.len", &blocks.len());
            let lefts: Vec<u32> = blocks
                .iter()
                .map(|b| b.left.0.wrapping_sub(t.pseq))
                .collect();
            crate::observations::sample("lefts", &lefts);
            crate::observations::sample(
                "blocks 0.right.0.wrapping sub",
                &blocks[0].right.0.wrapping_sub(blocks[0].left.0),
            );
        },
    )
}

#[test]
fn paws_drops_old_timestamps_and_segments_without_them() {
    crate::observations::collect(
        "state_machine/paws_drops_old_timestamps_and_segments_without_them",
        || {
            let mut t = T::with(quiet_cfg());
            t.c.listen(1000).unwrap();
            let opts = TcpOptions {
                timestamps: Some(Timestamps { val: 1000, ecr: 0 }),
                ..TcpOptions::default()
            };
            t.rx_opts(PEER_ISS, 0, Flags::SYN, 1000, &opts, &[])
                .unwrap();
            let synack = t.one();
            crate::observations::sample(
                "synack.opts.timestamps.ecr",
                &synack.opts.timestamps.unwrap().ecr,
            );
            t.pseq = PEER_ISS.wrapping_add(1);
            t.pack = synack.seq.wrapping_add(1);
            t.peer_ts = Some(Timestamps { val: 1001, ecr: 0 });
            t.ack().unwrap();
            crate::observations::sample("t.c.timestamps enabled", &t.c.timestamps_enabled());
            t.peer_ts = Some(Timestamps { val: 999, ecr: 0 });
            let (d, _) = t.rx(t.pseq, t.pack, Flags::ACK, b"stale").unwrap();
            crate::observations::sample("d.is empty", &d.is_empty());
            crate::observations::sample(
                "t.one.opts.timestamps.ecr",
                &t.one().opts.timestamps.unwrap().ecr,
            );
            t.peer_ts = None;
            let (d, _) = t.rx(t.pseq, t.pack, Flags::ACK, b"nots").unwrap();
            crate::observations::sample("d.is empty 2", &d.is_empty());
            t.none();
            crate::observations::sample("t.c.stats.paws dropped", &t.c.stats().paws_dropped);
            t.peer_ts = Some(Timestamps { val: 1002, ecr: 0 });
            let (d, _) = t.rx(t.pseq, t.pack, Flags::ACK, b"fresh").unwrap();
            crate::observations::pair("d", &d, &b"fresh");
        },
    )
}

#[test]
fn urgent_pointer_is_recorded_and_data_delivered_inline() {
    crate::observations::collect(
        "state_machine/urgent_pointer_is_recorded_and_data_delivered_inline",
        || {
            let mut t = T::est();
            let mut buf = vec![0u8; 80];
            let h = HeaderFields {
                src_port: PPORT,
                dst_port: LPORT,
                seq: Seq(t.pseq),
                ack: Seq(t.pack),
                flags: Flags::ACK | Flags::URG,
                window: 1000,
                urgent: 3,
            };
            let hl = wire::write_header(&mut buf, &h, &TcpOptions::default()).unwrap();
            buf[hl..hl + 4].copy_from_slice(b"urg!");
            buf.truncate(hl + 4);
            wire::fill_checksum(ips_in(), &mut buf).unwrap();
            let r = t.c.on_segment(0, ips_in(), &buf, &mut t.ring).unwrap();
            crate::observations::sample("r.len", &r.len());
            crate::observations::sample("t.c.urgent offset", &t.c.urgent_offset());
        },
    )
}

#[test]
fn abort_sends_reset_and_api_misuse_is_rejected() {
    crate::observations::collect(
        "state_machine/abort_sends_reset_and_api_misuse_is_rejected",
        || {
            let mut t = T::est();
            t.c.abort();
            let r = t.one();
            crate::observations::pair("r.flags r.seq", &(r.flags, r.seq), &(Flags::RST, t.pack));
            crate::observations::pair("t.c.state", &t.c.state(), &State::Closed);
            crate::observations::pair(
                "t.c.close reason",
                &t.c.close_reason(),
                &Some(CloseReason::Aborted),
            );
            crate::observations::sample(
                "write after abort",
                &matches!(t.c.write(1), Err(TcpError::InvalidState(State::Closed))),
            );
            crate::observations::sample(
                "close after abort",
                &matches!(t.c.close(), Err(TcpError::InvalidState(State::Closed))),
            );
            crate::observations::sample("listen after abort", &matches!(t.c.listen(0), Ok(())));
            crate::observations::sample(
                "second listen",
                &matches!(t.c.listen(0), Err(TcpError::InvalidState(State::Listen))),
            );

            let mut t = T::est();
            let seg = build(
                t.pseq,
                t.pack,
                Flags::ACK,
                1000,
                &TcpOptions::default(),
                b"x",
            );
            let mut small = vec![0u8; 10];
            crate::observations::pair(
                "ring size",
                &t.c.on_segment(0, ips_in(), &seg, &mut small).unwrap_err(),
                &TcpError::RingSizeMismatch,
            );
            let other = IpPair::V4 {
                src: [1, 2, 3, 4],
                dst: LOCAL,
            };
            let mut seg2 = seg.clone();
            wire::fill_checksum(other, &mut seg2).unwrap();
            crate::observations::pair(
                "other connection",
                &t.c.on_segment(0, other, &seg2, &mut t.ring).unwrap_err(),
                &TcpError::NotForThisConnection,
            );
            let mut bad = seg.clone();
            bad[20] ^= 1;
            crate::observations::sample(
                "checksum error",
                &matches!(
                    t.c.on_segment(0, ips_in(), &bad, &mut t.ring),
                    Err(TcpError::Wire(_))
                ),
            );
            let mut out = vec![0u8; 59];
            crate::observations::pair(
                "short buffer",
                &t.c.poll_transmit(0, &SendView::EMPTY, &mut out)
                    .unwrap_err(),
                &TcpError::BufferTooSmall,
            );
            t.c.write(10).unwrap();
            let mut out = vec![0u8; 2048];
            crate::observations::sample(
                "invalid send view",
                &matches!(
                    t.c.poll_transmit(0, &SendView::EMPTY, &mut out),
                    Err(TcpError::SendViewMissing { start: 0, end: 10 })
                ),
            );
            crate::observations::sample(
                "invalid MSS",
                &Connection::new(Config {
                    mss: 10,
                    ..quiet_cfg()
                })
                .is_err(),
            );
            crate::observations::sample(
                "invalid scale",
                &Connection::new(Config {
                    window_scale: Some(15),
                    ..quiet_cfg()
                })
                .is_err(),
            );
            crate::observations::sample(
                "invalid buffer",
                &Connection::new(Config {
                    recv_buffer: 0,
                    ..quiet_cfg()
                })
                .is_err(),
            );
        },
    )
}

#[test]
fn send_ranges_are_released_only_when_acknowledged() {
    crate::observations::collect(
        "state_machine/send_ranges_are_released_only_when_acknowledged",
        || {
            let mut t = T::est();
            t.send = b"0123456789".to_vec();
            t.c.write(10).unwrap();
            let d = t.one();
            crate::observations::pair("d.payload", &d.payload, &b"0123456789");
            crate::observations::sample("d.has Flags PSH", &d.has(Flags::PSH));
            crate::observations::sample(
                "t.c.take released.is none",
                &t.c.take_released().is_none(),
            );
            t.rx(t.pseq, t.pack.wrapping_add(4), Flags::ACK, &[])
                .unwrap();
            crate::observations::pair(
                "t.c.take released",
                &t.c.take_released(),
                &Some(vesper_warp_tcp::Released { start: 0, end: 4 }),
            );
            // Retransmission after RTO re-reads the caller's buffer for 4..10.
            let dl = t.c.poll_timeout().unwrap();
            t.now = dl;
            t.c.on_timeout(dl);
            let r = t.one();
            crate::observations::pair("r.payload", &r.payload, &b"456789");
            t.rx(t.pseq, t.pack.wrapping_add(10), Flags::ACK, &[])
                .unwrap();
            crate::observations::pair(
                "t.c.take released 2",
                &t.c.take_released(),
                &Some(vesper_warp_tcp::Released { start: 4, end: 10 }),
            );
            crate::observations::sample(
                "t.c.take released.is none 2",
                &t.c.take_released().is_none(),
            );
        },
    )
}

#[test]
fn karn_rule_skips_retransmitted_samples() {
    crate::observations::collect(
        "state_machine/karn_rule_skips_retransmitted_samples",
        || {
            let mut t = T::est();
            crate::observations::sample("t.c.rtt.has sample", &t.c.rtt().has_sample());
            let before = t.c.rtt().srtt_ns();
            t.send = vec![7u8; 100];
            t.c.write(100).unwrap();
            t.one();
            let dl = t.c.poll_timeout().unwrap();
            t.now = dl;
            t.c.on_timeout(dl);
            t.one();
            t.now += 5 * MS;
            t.rx(t.pseq, t.pack.wrapping_add(100), Flags::ACK, &[])
                .unwrap();
            crate::observations::pair("t.c.rtt.srtt ns", &t.c.rtt().srtt_ns(), &before);
        },
    )
}

#[test]
fn fin_respects_a_zero_send_window() {
    crate::observations::collect("state_machine/fin_respects_a_zero_send_window", || {
        let mut t = T::est();
        // Peer closes its window.
        t.rx_opts(t.pseq, t.pack, Flags::ACK, 0, &TcpOptions::default(), &[])
            .unwrap();
        crate::observations::sample("t.c.send window", &t.c.send_window());
        t.c.close().unwrap();
        t.none();
        // The persist timer sends the FIN as the probe.
        let d = t.c.poll_timeout().expect("persist timer armed");
        t.now = d;
        t.c.on_timeout(d);
        let f = t.one();
        crate::observations::sample("f.has Flags FIN", &f.has(Flags::FIN));
        crate::observations::sample("t.c.stats.window probes", &t.c.stats().window_probes);
    })
}

#[test]
fn fin_is_not_attached_beyond_the_window() {
    crate::observations::collect(
        "state_machine/fin_is_not_attached_beyond_the_window",
        || {
            let mut t = T::est();
            t.rx_opts(t.pseq, t.pack, Flags::ACK, 10, &TcpOptions::default(), &[])
                .unwrap();
            t.send = b"0123456789".to_vec();
            t.c.write(10).unwrap();
            t.c.close().unwrap();
            let d = t.one();
            crate::observations::sample("d.payload.len", &d.payload.len());
            crate::observations::sample("d.has Flags FIN", &d.has(Flags::FIN));
            t.none();
            t.rx_opts(
                t.pseq,
                t.pack.wrapping_add(10),
                Flags::ACK,
                10,
                &TcpOptions::default(),
                &[],
            )
            .unwrap();
            let f = t.one();
            crate::observations::sample("f.has Flags FIN", &f.has(Flags::FIN));
            crate::observations::pair("f.seq", &f.seq, &t.pack.wrapping_add(10));
        },
    )
}

#[test]
fn third_duplicate_ack_triggers_fast_retransmit() {
    crate::observations::collect(
        "state_machine/third_duplicate_ack_triggers_fast_retransmit",
        || {
            // RFC 5681 §3.2 / RFC 6675 DupThresh = 3: two duplicate ACKs are not
            // enough, the third retransmits the first unacknowledged segment.
            let mut t = T::est();
            let wide = |t: &mut T| {
                t.rx_opts(
                    t.pseq,
                    t.pack,
                    Flags::ACK,
                    60000,
                    &TcpOptions::default(),
                    &[],
                )
                .unwrap();
            };
            wide(&mut t);
            let mss = t.c.send_mss() as usize;
            t.send = vec![3u8; 4 * mss];
            t.c.write(4 * mss as u64).unwrap();
            let sent = t.tx();
            crate::observations::sample("sent.len", &sent.len());
            crate::observations::pair("sent 0.seq", &sent[0].seq, &t.pack);
            for _ in 0..2 {
                wide(&mut t);
                t.none();
            }
            crate::observations::sample("t.c.stats.retransmits", &t.c.stats().retransmits);
            wide(&mut t);
            let r = t.one();
            crate::observations::pair("r.seq", &r.seq, &t.pack);
            crate::observations::pair("r.payload.len", &r.payload.len(), &mss);
            crate::observations::sample("t.c.stats.retransmits 2", &t.c.stats().retransmits);
            crate::observations::sample("t.c.stats.dup acks", &t.c.stats().dup_acks);
        },
    )
}
