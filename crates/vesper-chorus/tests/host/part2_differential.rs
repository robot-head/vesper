//! Part 2 differential oracle suite: pins bit-for-bit behavior of
//! simnet, session (Monitor, LeakAuditor, RawSession, Session/Endpoint/MemoryNet),
//! raft wire codecs/checker/QuorumRule/run_cluster against exact
//! digests recorded from a pure Rust build (commit `cf28be7a`).

pub mod verdict;
use std::cell::Cell;
use std::rc::Rc;
use verdict::Trace;
use verdict::observe;
use vesper_chorus::chor::RoleId;
use vesper_chorus::parse::parse_choreography;
use vesper_chorus::raft::{
    AppendAck, Checker, Entry, QuorumRule, RaftAppendWireHeader, RaftConfig, Role as RaftRole,
    VoteReq, config_of, decode_batch, encode_batch, log_matching_violation, run_cluster,
};
use vesper_chorus::session::{
    Act, Branch, Case, ChorusError, End, FaultReason, LeakAuditor, MemoryNet, Message, Monitor,
    NetFail, Offer, Offered, RawSession, Rec, Recv, RoleName, S, Select, Send, Session, TryRecv,
    Var, Z, describe,
};
use vesper_chorus::simnet::{
    RoleStep, SimMode, SimNet, SimNetConfig, SimRole, SplitMix, run_roles,
};

fn record_word(h: &mut Vec<u8>, v: u64) {
    h.extend_from_slice(&v.to_le_bytes());
}
fn record_bytes(h: &mut Vec<u8>, bytes: &[u8]) {
    record_word(h, bytes.len() as u64);
    h.extend_from_slice(bytes);
}
fn record_str(h: &mut Vec<u8>, s: &str) {
    record_bytes(h, s.as_bytes());
}

// ---------------------------------------------------------------------------
// 1. Wire codecs, QuorumRule, config_of, log_matching_violation, Checker

fn diff_wire_and_checker(facts: &mut Trace) -> (Vec<u8>, usize) {
    let mut h = Vec::new();
    let mut cases = 0usize;
    let mut rng = SplitMix(0x7769_7265_5f66_757a);

    // Headers + batches (sizes 0..=256 including CONFIG_FLAG)
    for len in [0usize, 1, 2, 7, 64, 255, 256] {
        let hdr = RaftAppendWireHeader {
            term: rng.next_u64(),
            leader_id: rng.next_u64() as u32,
            follower_slot: rng.next_u64() as u32,
            prev_log_index: rng.next_u64(),
            prev_log_term: rng.next_u64(),
            leader_commit: rng.next_u64(),
        };
        let hb = hdr.encode();
        record_bytes(&mut h, &hb);
        let hdec = RaftAppendWireHeader::decode(&hb).expect("valid header");
        facts.push(hdec);
        facts.push(hdr);
        cases += 1;

        let entries: Vec<Entry> = (0..len)
            .map(|k| Entry {
                term: rng.next_u64(),
                cmd: if k % 5 == 0 {
                    rng.next_u64() | (1u64 << 63)
                } else {
                    rng.next_u64() & !(1u64 << 63)
                },
            })
            .collect();
        let bb = encode_batch(&hdr, &entries);
        record_bytes(&mut h, &bb);
        let (dh, de) = decode_batch(&bb).expect("valid batch");
        facts.push(dh);
        facts.push(hdr);
        facts.push(&de);
        facts.push(&entries);
        cases += 1;

        // Quorum/config checks on same log
        record_word(&mut h, config_of(&entries, 0b10101));
        cases += 1;
    }

    // Header errors
    for bad_len in [0usize, 1, 39, 41, 64] {
        let buf = vec![0xabu8; bad_len];
        let err = RaftAppendWireHeader::decode(&buf).unwrap_err();
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }

    // Batch errors: truncated header, count=257 (TooManyEntries), length mismatch
    for bad_len in [0usize, 43, 45, 61] {
        let mut buf = vec![0u8; bad_len];
        if bad_len == 45 {
            buf[40..44].copy_from_slice(&0u32.to_be_bytes());
        }
        let err = decode_batch(&buf).unwrap_err();
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }
    {
        let mut buf = vec![0u8; 44];
        buf[40..44].copy_from_slice(&257u32.to_be_bytes());
        let err = decode_batch(&buf).unwrap_err();
        facts.push(&err);
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }

    // AppendAck valid + error cases
    for acc in [false, true] {
        let ack = AppendAck {
            follower_id: rng.next_u64() as u32,
            term: rng.next_u64(),
            match_index: rng.next_u64(),
            accepted: acc,
        };
        let b = ack.encode();
        record_bytes(&mut h, &b);
        facts.push(AppendAck::decode(&b).unwrap());
        facts.push(ack);
        cases += 1;
    }
    for flag in [2u8, 17, 255] {
        let mut b = [0u8; 21];
        b[20] = flag;
        let err = AppendAck::decode(&b).unwrap_err();
        facts.push(&err);
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }
    for bad_len in [0usize, 20, 22] {
        let err = AppendAck::decode(&vec![0u8; bad_len]).unwrap_err();
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }

    // VoteReq valid + error cases
    for _ in 0..8 {
        let vr = VoteReq {
            term: rng.next_u64(),
            candidate: rng.next_u64() as u32,
            last_log_index: rng.next_u64(),
            last_log_term: rng.next_u64(),
        };
        let b = vr.encode();
        record_bytes(&mut h, &b);
        facts.push(VoteReq::decode(&b).unwrap());
        facts.push(vr);
        cases += 1;
    }
    for bad_len in [0usize, 27, 29] {
        let err = VoteReq::decode(&vec![0u8; bad_len]).unwrap_err();
        record_str(&mut h, &format!("{err:?}"));
        cases += 1;
    }

    // QuorumRule sizes 0..=64
    for n in 0..=64u32 {
        record_word(&mut h, u64::from(QuorumRule::Majority.size(n)));
        record_word(&mut h, u64::from(QuorumRule::HalfFloor.size(n)));
        cases += 2;
    }

    // log_matching_violation + Checker invariants
    let a = [
        Entry { term: 1, cmd: 10 },
        Entry { term: 2, cmd: 20 },
        Entry { term: 3, cmd: 30 },
    ];
    let b = [
        Entry { term: 1, cmd: 10 },
        Entry { term: 2, cmd: 99 },
        Entry { term: 3, cmd: 30 },
    ];
    let c = [
        Entry { term: 1, cmd: 10 },
        Entry { term: 3, cmd: 20 },
        Entry { term: 4, cmd: 30 },
    ];
    let v_ab = log_matching_violation(&a, &b);
    let v_ac = log_matching_violation(&a, &c);
    record_word(&mut h, v_ab.map_or(u64::MAX, |x| x as u64));
    record_word(&mut h, v_ac.map_or(u64::MAX, |x| x as u64));
    cases += 2;

    let mut chk = Checker::default();
    chk.leader_elected(10, 1, 0);
    chk.leader_elected(20, 1, 0);
    chk.logs_changed(30, 0, &[&a, &a, &c]);
    chk.committed(40, 0, &a, 2);
    chk.committed(50, 1, &b, 2);
    record_word(&mut h, chk.checks);
    record_word(&mut h, chk.committed_len() as u64);
    record_word(&mut h, chk.leaders().len() as u64);
    record_str(&mut h, &format!("{:?}", chk.violation));
    let mut chk2 = Checker::default();
    chk2.leader_elected(15, 2, 1);
    chk2.leader_elected(25, 2, 3);
    chk2.compacted_changed(30, 0, 1);
    record_str(&mut h, &format!("{:?}", chk2.violation));
    cases += 2;

    (h, cases)
}

// ---------------------------------------------------------------------------
// 2. SplitMix & SimNet & run_roles

struct SndPing(u64);
impl Message for SndPing {
    const LABEL: &'static str = "Ping";
    const PAYLOAD: &'static str = "U64";
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_be_bytes());
    }
    fn decode(bytes: &[u8]) -> Result<Self, String> {
        let a: [u8; 8] = bytes.try_into().map_err(|_| "bad len".to_string())?;
        Ok(Self(u64::from_be_bytes(a)))
    }
}

struct RecvPing(u64);
impl Message for RecvPing {
    const LABEL: &'static str = "Ping";
    const PAYLOAD: &'static str = "U64";
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_be_bytes());
    }
    fn decode(bytes: &[u8]) -> Result<Self, String> {
        let a: [u8; 8] = bytes.try_into().map_err(|_| "bad len".to_string())?;
        Ok(Self(u64::from_be_bytes(a)))
    }
}

type PingInitiator = Session<Send<B, SndPing, Recv<B, RecvPing, End>>>;
type PingResponder = Session<Recv<A, SndPing, Send<A, RecvPing, End>>>;
type RetryInitiator = Session<Rec<Send<B, Yes, Offer<B, Branch<Yes, Var<Z>>, Branch<No, End>>>>>;
type RetryResponder =
    Session<Rec<Recv<A, Yes, Act<WorkAct, Select<A, Branch<Yes, Var<Z>>, Branch<No, End>>>>>>;
type ChoiceSender = Session<
    vesper_chorus::session::SelectN<
        B,
        vesper_chorus::session::BCons<
            Branch<Yes, End>,
            vesper_chorus::session::BCons<Branch<No, End>, vesper_chorus::session::BNil>,
        >,
    >,
>;
type ChoiceReceiver = Session<
    vesper_chorus::session::OfferN<
        A,
        vesper_chorus::session::BCons<
            Branch<No, End>,
            vesper_chorus::session::BCons<Branch<Yes, End>, vesper_chorus::session::BNil>,
        >,
    >,
>;

struct SimBob {
    s: Option<PingResponder>,
}
struct A;
impl RoleName for A {
    const NAME: &'static str = "A";
}
struct B;
impl RoleName for B {
    const NAME: &'static str = "B";
}

struct SimAlicePoll {
    sent: Option<Session<Recv<B, RecvPing, End>>>,
    init: Option<PingInitiator>,
    done_sum: Rc<Cell<u64>>,
}
impl SimRole for SimAlicePoll {
    fn step(&mut self) -> Result<RoleStep, ChorusError> {
        if let Some(s) = self.init.take() {
            let s2 = match s.send(&SndPing(42)) {
                Ok(n) => n,
                Err(f) => return Err(f.into_error()),
            };
            self.sent = Some(s2);
            return Ok(RoleStep::Progress);
        }
        let Some(s) = self.sent.take() else {
            return Ok(RoleStep::Done);
        };
        match s.try_recv() {
            TryRecv::Ready((RecvPing(v), end)) => {
                self.done_sum.set(self.done_sum.get() + v);
                end.close();
                Ok(RoleStep::Done)
            }
            TryRecv::Empty(s) => {
                self.sent = Some(s);
                Ok(RoleStep::Blocked)
            }
            TryRecv::Fault(f) => Err(f.into_error()),
        }
    }
}

impl SimRole for SimBob {
    fn step(&mut self) -> Result<RoleStep, ChorusError> {
        let Some(s) = self.s.take() else {
            return Ok(RoleStep::Done);
        };
        match s.try_recv() {
            TryRecv::Ready((SndPing(v), s)) => {
                let s = match s.send(&RecvPing(v * 2)) {
                    Ok(n) => n,
                    Err(f) => return Err(f.into_error()),
                };
                s.close();
                Ok(RoleStep::Done)
            }
            TryRecv::Empty(s) => {
                self.s = Some(s);
                Ok(RoleStep::Blocked)
            }
            TryRecv::Fault(f) => Err(f.into_error()),
        }
    }
}

fn diff_simnet(facts: &mut Trace) -> (Vec<u8>, usize) {
    let mut h = Vec::new();
    let mut cases = 0usize;

    let mut sm = SplitMix(123456789);
    for _ in 0..50 {
        record_word(&mut h, sm.next_u64());
        record_word(&mut h, sm.range(10, 10));
        record_word(&mut h, sm.range(100, 50));
        record_word(&mut h, sm.range(1000, 99999));
        record_word(&mut h, u64::from(sm.chance(0)));
        record_word(&mut h, u64::from(sm.chance(333)));
        record_word(&mut h, u64::from(sm.chance(1000)));
        cases += 7;
    }

    let chor =
        parse_choreography("roles A, B; A -> B: Ping(U64); B -> A: Ping(U64);").expect("parses");

    for seed in [1u64, 42, 999] {
        let net = SimNet::new(
            seed,
            SimNetConfig {
                min_latency_ns: 1_000,
                max_latency_ns: 50_000,
                duplicate_per_mille: 300,
            },
        );
        let audit = LeakAuditor::new();
        let sa: PingInitiator = Session::bind(&chor, "A", 7 + seed, net.handle(), &audit).unwrap();
        let sb: PingResponder = Session::bind(&chor, "B", 7 + seed, net.handle(), &audit).unwrap();
        let sum_a = Rc::new(Cell::new(0));
        let a = SimAlicePoll {
            init: Some(sa),
            sent: None,
            done_sum: Rc::clone(&sum_a),
        };
        let b = SimBob { s: Some(sb) };
        let rep = run_roles(
            SimMode::Record(seed),
            &net,
            &mut [Box::new(a), Box::new(b)],
            10_000,
        )
        .expect("run_roles succeeds");
        record_word(&mut h, sum_a.get());
        record_word(&mut h, rep.end_ns);
        record_word(&mut h, rep.stats.sent);
        record_word(&mut h, rep.stats.delivered);
        record_word(&mut h, rep.stats.duplicated);
        record_word(&mut h, rep.undelivered as u64);
        record_word(&mut h, audit.counts().opened);
        record_word(&mut h, audit.counts().closed);
        record_word(&mut h, audit.counts().faulted);
        record_word(&mut h, audit.counts().leaked);
        record_word(&mut h, audit.counts().duplicates_discarded);
        facts.count(audit.open());
        cases += 1;

        // Replay verification
        let net_r = SimNet::new(
            seed,
            SimNetConfig {
                min_latency_ns: 1_000,
                max_latency_ns: 50_000,
                duplicate_per_mille: 300,
            },
        );
        let audit_r = LeakAuditor::new();
        let sar: PingInitiator =
            Session::bind(&chor, "A", 7 + seed, net_r.handle(), &audit_r).unwrap();
        let sbr: PingResponder =
            Session::bind(&chor, "B", 7 + seed, net_r.handle(), &audit_r).unwrap();
        let ar = SimAlicePoll {
            init: Some(sar),
            sent: None,
            done_sum: Rc::new(Cell::new(0)),
        };
        let br = SimBob { s: Some(sbr) };
        let rep_r = run_roles(
            SimMode::Replay(rep.journal.clone()),
            &net_r,
            &mut [Box::new(ar), Box::new(br)],
            10_000,
        )
        .expect("replay succeeds");
        facts.push(rep_r.end_ns);
        facts.push(rep.end_ns);
        facts.push(&rep_r.stats);
        facts.push(&rep.stats);
        cases += 1;
    }

    (h, cases)
}

// ---------------------------------------------------------------------------
// 3. Session, Monitor, LeakAuditor, Endpoint reorder & errors

struct Yes(u64);
impl Message for Yes {
    const LABEL: &'static str = "Yes";
    const PAYLOAD: &'static str = "Num";
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_be_bytes());
    }
    fn decode(bytes: &[u8]) -> Result<Self, String> {
        Ok(Self(u64::from_be_bytes(
            bytes.try_into().map_err(|_| "bad len".to_string())?,
        )))
    }
}
struct No;
impl Message for No {
    const LABEL: &'static str = "No";
    const PAYLOAD: &'static str = "Unit";
    fn encode(&self, _out: &mut Vec<u8>) {}
    fn decode(bytes: &[u8]) -> Result<Self, String> {
        bytes
            .is_empty()
            .then_some(Self)
            .ok_or_else(|| "non-empty".to_string())
    }
}
struct WorkAct;
impl vesper_chorus::session::ActionName for WorkAct {
    const NAME: &'static str = "tick";
}

type RecProtoA = Rec<Send<B, Yes, Var<Z>>>;
type RecProtoWrong = Rec<Send<B, No, Var<Z>>>;

fn diff_session(facts: &mut Trace) -> (Vec<u8>, usize) {
    let mut h = Vec::new();
    let mut cases = 0usize;

    let chor = parse_choreography(
        "roles A, B; rec Loop { A -> B: Yes(Num); B: tick; B -> A { Yes(Num) { continue Loop; } No(Unit) { end; } } }",
    )
    .expect("parses");

    // Monitor errors & state inspection
    for role in ["A", "B", "Ghost"] {
        match Monitor::new(&chor, role) {
            Ok(mut m) => {
                record_str(&mut h, &format!("{:?}", m.current()));
                record_word(&mut h, u64::from(m.is_end()));
                record_word(&mut h, m.awaiting().map_or(u64::MAX, |r| u64::from(r.0)));
                record_word(&mut h, m.role_id("B").map_or(u64::MAX, |r| u64::from(r.0)));
                let s_err = m.on_send(RoleId(1), "Bogus", "Num");
                record_str(
                    &mut h,
                    &s_err.err().map_or(String::new(), |e| e.to_string()),
                );
                if role == "A" {
                    m.on_send(RoleId(1), "Yes", "Num").unwrap();
                    record_str(&mut h, &format!("{:?}", m.current()));
                } else {
                    m.on_recv(RoleId(0), "Yes", "Num").unwrap();
                    record_str(&mut h, &format!("{:?}", m.current()));
                    let a_err = m.on_send(RoleId(0), "Yes", "Num").unwrap_err();
                    record_str(&mut h, &a_err.to_string());
                    m.on_action("tick").unwrap();
                    record_str(&mut h, &format!("{:?}", m.current()));
                }
            }
            Err(e) => {
                record_str(&mut h, &e.to_string());
            }
        }
        cases += 1;
    }

    // Typestate mismatch on Session::bind vs valid describe
    let loop_chor =
        parse_choreography("roles A, B; rec Loop { A -> B: Yes(Num); continue Loop; }").unwrap();
    let net_m = MemoryNet::new();
    let aud_m = LeakAuditor::new();
    let Err(bind_err) = Session::<RecProtoWrong>::bind(&loop_chor, "A", 1, net_m.handle(), &aud_m)
    else {
        facts.flag(false);
        return (h, cases);
    };
    facts.flag(true);
    record_str(&mut h, &bind_err.to_string());
    let ok_desc = describe::<RecProtoA>(&loop_chor);
    facts.flag(ok_desc.is_ok());
    cases += 2;

    // LeakAuditor + RawSession open / close error / leak
    {
        let aud = LeakAuditor::new();
        let r1 = RawSession::open(&chor, "A", 1, &aud).unwrap();
        let err_r = r1.close().unwrap_err().0;
        record_str(&mut h, &err_r.to_string());
        let r2 = RawSession::open(&chor, "A", 2, &aud).unwrap();
        drop(r2); // leaked
        let r3 = RawSession::open(&chor, "A", 3, &aud).unwrap();
        r3.fault(FaultReason::Crash);
        let c = aud.counts();
        record_word(&mut h, c.opened);
        record_word(&mut h, c.closed);
        record_word(&mut h, c.faulted);
        record_word(&mut h, c.leaked);
        let leaks = aud.leaks();
        record_word(&mut h, leaks.len() as u64);
        if let Some(l) = leaks.first() {
            record_word(&mut h, l.channel);
            record_str(&mut h, &l.role);
            record_str(&mut h, &l.state);
        }
        cases += 1;
    }

    // MemoryNet + duplicate discard + out-of-order delivery + Exhausted error + REORDER_LIMIT error
    {
        let net = MemoryNet::new();
        let aud = LeakAuditor::new();
        let sa: RetryInitiator = Session::bind(&chor, "A", 10, net.handle(), &aud).unwrap();
        let sb: RetryResponder = Session::bind(&chor, "B", 10, net.handle(), &aud).unwrap();

        let sa = sa.enter();
        let sb = sb.enter();
        // Send Yes from A -> B, plus duplicate frame injected with seq 0
        let sa = sa.send(&Yes(11)).unwrap();
        net.inject(vesper_chorus::session::Frame {
            channel: 10,
            from: RoleId(0),
            to: RoleId(1),
            seq: 0,
            label: "Yes".into(),
            payload_ty: "Num".into(),
            body: 999u64.to_be_bytes().to_vec(),
        });
        let (Yes(got), sb) = sb.recv().unwrap();
        facts.count(got);
        let sb = sb.act();
        let sb = sb.select_left(&Yes(22)).unwrap();
        let Offered::Left(Yes(back), sa) = sa.offer().unwrap() else {
            facts.flag(false);
            return (h, cases);
        };
        facts.flag(true);
        facts.count(back);
        // Loop second iteration -> No -> End
        let sa = sa.repeat().send(&Yes(33)).unwrap();
        let (Yes(got2), sb) = sb.repeat().recv().unwrap();
        facts.count(got2);
        let sb = sb.act();
        let sb = sb.select_right(&No).unwrap();
        sb.close();
        let Offered::Right(No, sa) = sa.offer().unwrap() else {
            facts.flag(false);
            return (h, cases);
        };
        facts.flag(true);
        sa.close();
        let counts = aud.counts();
        record_word(&mut h, counts.opened);
        record_word(&mut h, counts.closed);
        record_word(&mut h, counts.duplicates_discarded);
        cases += 1;

        // Reorder far ahead violation + NetFail error string
        let net2 = MemoryNet::new();
        let aud2 = LeakAuditor::new();
        let sc: RetryResponder = Session::bind(&chor, "B", 20, net2.handle(), &aud2).unwrap();
        let sc = sc.enter();
        net2.inject(vesper_chorus::session::Frame {
            channel: 20,
            from: RoleId(0),
            to: RoleId(1),
            seq: 5000,
            label: "Yes".into(),
            payload_ty: "Num".into(),
            body: 1u64.to_be_bytes().to_vec(),
        });
        let Err(f) = sc.recv() else {
            facts.flag(false);
            return (h, cases);
        };
        facts.flag(true);
        let f_err = f.into_error();
        record_str(&mut h, &f_err.to_string());
        record_str(&mut h, &format!("{:?}", NetFail::Timeout));
        cases += 1;
    }

    // Exhausted SelectN/OfferN branch mismatch check
    {
        let chor_c =
            parse_choreography("roles A, B; A -> B { Yes(Num) { end; } No(Unit) { end; } }")
                .unwrap();
        let net = MemoryNet::new();
        let aud = LeakAuditor::new();
        let sa: ChoiceSender = Session::bind(&chor_c, "A", 30, net.handle(), &aud).unwrap();
        let sb: ChoiceReceiver = Session::bind(&chor_c, "B", 30, net.handle(), &aud).unwrap();
        let sa = sa
            .select::<Yes, vesper_chorus::session::Here>(&Yes(7))
            .unwrap();
        sa.close();
        let c = sb.offer().unwrap();
        record_str(&mut h, c.label());
        match c.split() {
            Ok(Case::Other(rest)) => match rest.split() {
                Ok(Case::This(Yes(v), s)) => {
                    record_word(&mut h, v);
                    s.close();
                }
                Ok(Case::Other(empty)) => {
                    record_str(&mut h, &empty.exhausted().into_error().to_string());
                }
                Err(f) => record_str(&mut h, &f.error().to_string()),
            },
            Ok(Case::This(No, s)) => {
                record_str(&mut h, "No");
                s.close();
            }
            Err(f) => record_str(&mut h, &f.error().to_string()),
        };
        cases += 1;
    }

    let _unused: Option<Select<A, End, End>> = None;
    let _unused2: Option<S<Z>> = None;

    (h, cases)
}

// ---------------------------------------------------------------------------
// 4. Raft run_cluster across configs + replay + error strings

fn digest_raft_report(h: &mut Vec<u8>, rep: &vesper_chorus::raft::RaftRunReport) {
    record_word(h, rep.digest);
    record_str(h, &format!("{:?}", rep.violation));
    record_word(h, rep.open_sessions);
    record_word(h, rep.audit.opened);
    record_word(h, rep.audit.closed);
    record_word(h, rep.audit.faulted);
    record_word(h, rep.audit.leaked);
    record_word(h, rep.checks);
    record_word(h, rep.committed as u64);
    record_word(h, rep.end_ns);
    record_word(h, rep.leaders.len() as u64);
    for (&term, &node) in &rep.leaders {
        record_word(h, term);
        record_word(h, u64::from(node));
    }
    for &m in &rep.members {
        record_word(h, m);
    }
    record_word(h, rep.stats.elections);
    record_word(h, rep.stats.leaders_elected);
    record_word(h, rep.stats.max_term);
    record_word(h, rep.stats.sent);
    record_word(h, rep.stats.dropped);
    record_word(h, rep.stats.partitioned);
    record_word(h, rep.stats.duplicated);
    record_word(h, rep.stats.crashes);
    record_word(h, rep.stats.stale_responses);
    record_word(h, rep.stats.duplicate_requests);
    record_word(h, rep.stats.rejected_frames);
    record_word(h, rep.stats.timeouts);
    record_word(h, rep.stats.proposals);
    record_word(h, rep.stats.compactions);
    record_word(h, rep.stats.snapshots_sent);
    record_word(h, rep.stats.snapshots_installed);
    record_word(h, rep.stats.config_changes);
    record_word(h, rep.stats.leader_step_downs);
    record_word(h, rep.stats.sticky_vote_denials);
    record_word(h, rep.stats.persists);
    record_word(h, rep.stats.disk_syncs);
    record_word(h, rep.stats.recoveries);
    record_word(h, rep.stats.torn_crashes);
    record_word(h, rep.stats.torn_entries_lost);
    record_word(h, rep.stats.torn_bytes_dropped);
    record_word(h, rep.stats.disk_truncations);
    record_word(h, rep.stats.disk_snapshots);
}

fn diff_raft(facts: &mut Trace) -> (Vec<u8>, usize) {
    let mut h = Vec::new();
    let mut cases = 0usize;

    // Default 5-node
    for seed in [1u64, 2, 3, 7, 42] {
        let cfg = RaftConfig::new(5);
        let rep = run_cluster(seed, &cfg, None).expect("5-node");
        facts.flag(rep.violation.is_none());
        facts.count(rep.open_sessions);
        digest_raft_report(&mut h, &rep);
        cases += 1;

        // Replay check on seed 1
        if seed == 1 {
            let rep_r = run_cluster(seed, &cfg, Some(rep.journal)).expect("replay");
            facts.push(rep_r.digest);
            facts.push(rep.digest);
            cases += 1;
        }
    }

    // 7-node stress
    for seed in [10u64, 11] {
        let mut cfg = RaftConfig::new(7);
        cfg.drop_per_mille = 80;
        cfg.duplicate_per_mille = 150;
        let rep = run_cluster(seed, &cfg, None).expect("7-node");
        facts.flag(rep.violation.is_none());
        digest_raft_report(&mut h, &rep);
        cases += 1;
    }

    // HalfFloor negative check
    for seed in [1u64, 2, 3] {
        let mut cfg = RaftConfig::new(5);
        cfg.quorum = QuorumRule::HalfFloor;
        cfg.crashes = false;
        cfg.partitions = false;
        let rep = run_cluster(seed, &cfg, None).expect("halffloor");
        digest_raft_report(&mut h, &rep);
        cases += 1;
    }

    // Snapshots
    for seed in [1u64, 4, 9] {
        let mut cfg = RaftConfig::new(5);
        cfg.snapshot_threshold = 4;
        cfg.duration_ns = 3_000_000_000;
        let rep = run_cluster(seed, &cfg, None).expect("snapshots");
        facts.flag(rep.violation.is_none());
        digest_raft_report(&mut h, &rep);
        cases += 1;
    }

    // Membership changes + combined
    for seed in [1u64, 5] {
        let mut cfg = RaftConfig::new(5);
        cfg.initial_members = 3;
        cfg.membership_per_mille = 400;
        cfg.min_members = 3;
        cfg.snapshot_threshold = 4;
        cfg.duration_ns = 3_000_000_000;
        let rep = run_cluster(seed, &cfg, None).expect("membership+snapshots");
        facts.flag(rep.violation.is_none());
        digest_raft_report(&mut h, &rep);
        cases += 1;
    }

    // Durable (torn=0 matches non-durable) + torn crashes + unsafe reply_before_sync
    {
        let mut cfg_mem = RaftConfig::new(5);
        cfg_mem.snapshot_threshold = 5;
        let rep_mem = run_cluster(1, &cfg_mem, None).unwrap();
        let mut cfg_dur = cfg_mem;
        cfg_dur.durable = true;
        let rep_dur = run_cluster(1, &cfg_dur, None).unwrap();
        facts.push(rep_dur.digest);
        facts.push(rep_mem.digest);
        digest_raft_report(&mut h, &rep_dur);
        cases += 1;

        for seed in [1u64, 2] {
            let mut cfg_t = RaftConfig::new(5);
            cfg_t.durable = true;
            cfg_t.torn_crash_per_mille = 200;
            cfg_t.snapshot_threshold = 5;
            let rep_t = run_cluster(seed, &cfg_t, None).unwrap();
            facts.flag(rep_t.violation.is_none());
            digest_raft_report(&mut h, &rep_t);
            cases += 1;
        }

        let mut cfg_unsafe = RaftConfig::new(5);
        cfg_unsafe.durable = true;
        cfg_unsafe.torn_crash_per_mille = 400;
        cfg_unsafe.reply_before_sync = true;
        cfg_unsafe.propose_per_mille = 900;
        let rep_u = run_cluster(3, &cfg_unsafe, None).unwrap();
        digest_raft_report(&mut h, &rep_u);
        cases += 1;
    }

    // All 7 config validation error cases
    let bad_configs = [
        RaftConfig::new(0),
        {
            let mut c = RaftConfig::new(5);
            c.election_min_ns = 500;
            c.election_max_ns = 100;
            c
        },
        {
            let mut c = RaftConfig::new(5);
            c.max_batch = 257;
            c
        },
        {
            let mut c = RaftConfig::new(5);
            c.snapshot_threshold = 4;
            c.max_log = 300;
            c
        },
        {
            let mut c = RaftConfig::new(5);
            c.initial_members = 0;
            c
        },
        {
            let mut c = RaftConfig::new(64);
            c.membership_per_mille = 100;
            c
        },
        {
            let mut c = RaftConfig::new(5);
            c.torn_crash_per_mille = 50;
            c
        },
    ];
    for c in bad_configs {
        let e = run_cluster(1, &c, None).unwrap_err();
        record_str(&mut h, &format!("{e:?}"));
        cases += 1;
    }

    let _ = RaftRole::Follower;
    (h, cases)
}

// Optional dump for comparing independent reference builds. Pin values
// and the gate verdict both live in the Vesper consumer.
fn dump(names: &[&str], results: &[(Vec<u8>, usize)]) {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x100_0000_01b3;
    for (name, (bytes, cases)) in names.iter().zip(results) {
        let digest = bytes
            .iter()
            .fold(OFFSET, |h, &b| (h ^ u64::from(b)).wrapping_mul(PRIME));
        println!("const PIN_{name}: (u64, usize) = ({digest:#018x}, {cases});");
    }
}

observe!(part2_differential_against_cf28be7a_pin, facts, {
    let results = [
        diff_wire_and_checker(&mut facts),
        diff_simnet(&mut facts),
        diff_session(&mut facts),
        diff_raft(&mut facts),
    ];
    let print_pin = std::env::var("VESPER_CHORUS_PRINT_PIN").is_ok();
    if print_pin {
        dump(&["WIRE", "SIMNET", "SESSION", "RAFT"], &results);
    }
    facts.flag(print_pin);
    if !print_pin {
        for (bytes, cases) in results {
            facts.bytes(&bytes);
            facts.count(cases);
        }
        facts.count(vesper_chorus::port_live_allocations());
    }
});
