//! Observe both workers over separate loopback sockets and fresh stores.
//! The Vesper test supplies the script and checks the ordered transcript.
#![cfg(target_os = "linux")]

mod build;
mod client;

use client::{Trace, replica};
use serde::Serialize;
use serde_json::Value;
use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const PACKAGE: &str = "packages/vesper-tempest-replica";
const WORKER_FLAG: &str = "--replica";
const TIMEOUT: Duration = Duration::from_secs(30);
const RETRY: Duration = Duration::from_millis(5);
const LENGTH_BYTES: usize = size_of::<u32>();
const CASE: &str = "VESPER_TEST_CASE";
const PLAN: &str = "replica_scripts";
const WORKERS: &str = "vesper_worker_matches_the_rust_worker_on_chorus_requests";

/// What the coordinator asks of a worker. The variants and fields are those
/// of `Request` in `src/transport.rs`, so that `serde_json` writes the same
/// JSON.
#[derive(Serialize)]
enum Request<'a> {
    Campaign(u64),
    Vote(&'a [u8]),
    Elect {
        votes: u64,
        now: u64,
    },
    Propose(u64),
    Prepare(u32),
    Append(&'a [u8]),
    Acknowledge {
        peer: u32,
        last: u64,
        now: u64,
        frame: &'a [u8],
    },
    Shutdown,
}

/// A worker process and its connection.
struct Worker {
    child: Child,
    socket: TcpStream,
    hello: Value,
}

impl Worker {
    fn start(exe: &Path, id: u32, nodes: u32, dir: &Path) -> Self {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let mut child = Command::new(exe)
            .arg(WORKER_FLAG)
            .arg(listener.local_addr().unwrap().port().to_string())
            .arg(id.to_string())
            .arg(nodes.to_string())
            .arg(dir)
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        listener.set_nonblocking(true).unwrap();
        let deadline = Instant::now() + TIMEOUT;
        let socket = loop {
            match listener.accept() {
                Ok((socket, _)) => break socket,
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    if let Some(status) = child.try_wait().unwrap() {
                        panic!("worker exited before connecting: {status}");
                    }
                    if Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        panic!("timed out starting worker {id}");
                    }
                    std::thread::sleep(RETRY);
                }
                Err(e) => panic!("accept worker connection: {e}"),
            }
        };
        socket.set_nodelay(true).unwrap();
        socket.set_read_timeout(Some(TIMEOUT)).unwrap();
        socket.set_write_timeout(Some(TIMEOUT)).unwrap();
        let mut worker = Self {
            child,
            socket,
            hello: Value::Null,
        };
        worker.hello = worker.recv().expect("the worker's first message");
        worker
    }

    fn send(&mut self, request: &Request<'_>) {
        let bytes = serde_json::to_vec(request).unwrap();
        let length = u32::try_from(bytes.len()).unwrap();
        // A refused request closes the connection: the write may fail then.
        let _ = self.socket.write_all(&length.to_be_bytes());
        let _ = self.socket.write_all(&bytes);
    }

    fn recv(&mut self) -> Option<Value> {
        let mut header = [0; LENGTH_BYTES];
        if let Err(e) = self.socket.read_exact(&mut header) {
            match e.kind() {
                ErrorKind::UnexpectedEof | ErrorKind::ConnectionReset => return None,
                _ => panic!("read reply header: {e}"),
            }
        }
        let mut bytes = vec![0; u32::from_be_bytes(header) as usize];
        self.socket
            .read_exact(&mut bytes)
            .expect("complete reply frame");
        Some(serde_json::from_slice(&bytes).unwrap())
    }

    /// The reply, or `None` once the worker has ended; the exit code is
    /// then `Err`.
    fn call(&mut self, request: &Request<'_>) -> Result<Value, Option<i32>> {
        self.send(request);
        self.recv()
            .ok_or_else(|| self.child.wait().ok().and_then(|status| status.code()))
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The workers of one kind and the frames the script holds.
struct Cluster {
    workers: Vec<Worker>,
    vote: Vec<u8>,
    batch: Vec<u8>,
    batch_last: u64,
    reply: Vec<u8>,
    ended: Vec<bool>,
}

impl Cluster {
    fn start(exe: &Path, root: &Path, nodes: u32) -> Self {
        Self {
            workers: (0..nodes)
                .map(|id| {
                    let dir = root.join(id.to_string());
                    Worker::start(exe, id, nodes, &dir)
                })
                .collect(),
            vote: Vec::new(),
            batch: Vec::new(),
            batch_last: 0,
            reply: Vec::new(),
            ended: vec![false; nodes as usize],
        }
    }

    fn shutdown(&mut self, id: usize) -> Outcome {
        if self.ended[id] {
            return None;
        }
        let worker = &mut self.workers[id];
        let result = worker.call(&Request::Shutdown);
        let code = worker.child.wait().unwrap().code();
        Some(result.map(|value| serde_json::json!([value, code])))
    }

    /// A command can target one worker or a saved frame slot. No process
    /// is contacted on a frame edit or after a worker has exited.
    fn step(&mut self, [op, target, first, second]: [u64; COMMAND_WORDS]) -> Outcome {
        let request = match op {
            CAMPAIGN => Request::Campaign(first),
            VOTE => Request::Vote(&self.vote),
            ELECT => Request::Elect {
                votes: first,
                now: second,
            },
            PROPOSE => Request::Propose(first),
            PREPARE => Request::Prepare(first.try_into().unwrap()),
            APPEND => Request::Append(&self.batch),
            ACK => Request::Acknowledge {
                peer: first.try_into().unwrap(),
                last: self.batch_last,
                now: second,
                frame: &self.reply,
            },
            CUT | FLIP => {
                let bytes = match target {
                    VOTE_FRAME => &mut self.vote,
                    BATCH_FRAME => &mut self.batch,
                    REPLY_FRAME => &mut self.reply,
                    _ => panic!("unknown frame slot {target}"),
                };
                let at = usize::try_from(first).unwrap_or(usize::MAX);
                if op == CUT {
                    bytes.truncate(at);
                } else if let Some(byte) = bytes.get_mut(at) {
                    *byte ^= u8::try_from(second).unwrap();
                }
                return None;
            }
            _ => panic!("unknown script operation {op}"),
        };
        let node = usize::try_from(target).unwrap();
        if self.ended[node] {
            return None;
        }
        let outcome = self.workers[node].call(&request);
        match (op, &outcome) {
            (CAMPAIGN, Ok(frame)) => self.vote = bytes_of(frame),
            (APPEND, Ok(frame)) => self.reply = bytes_of(frame),
            (PREPARE, Ok(pair)) => {
                self.batch_last = pair[0].as_u64().unwrap();
                self.batch = bytes_of(&pair[1]);
            }
            (_, Err(_)) => self.ended[node] = true,
            _ => {}
        }
        Some(outcome)
    }
}

fn bytes_of(value: &Value) -> Vec<u8> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|b| u8::try_from(b.as_u64().unwrap()).unwrap())
        .collect()
}

// The script wire is a header, then one seed and fixed-width commands per
// cluster. See tests/integration/tempest/src/replica.ves.
const COMMAND_WORDS: usize = 4;
const CAMPAIGN: u64 = 0;
const VOTE: u64 = 1;
const ELECT: u64 = 2;
const PROPOSE: u64 = 3;
const PREPARE: u64 = 4;
const APPEND: u64 = 5;
const ACK: u64 = 6;
const CUT: u64 = 7;
const FLIP: u64 = 8;
const VOTE_FRAME: u64 = 0;
const BATCH_FRAME: u64 = 1;
const REPLY_FRAME: u64 = 2;

fn word(input: &mut &[u8]) -> u64 {
    let mut bytes = [0; size_of::<u64>()];
    input.read_exact(&mut bytes).expect("complete script word");
    u64::from_le_bytes(bytes)
}

const NO_REQUEST: u64 = 0;
const RESPONSE: u64 = 1;
const REFUSED: u64 = 2;
type Outcome = Option<Result<Value, Option<i32>>>;

fn status(outcome: &Outcome) -> u64 {
    match outcome {
        None => NO_REQUEST,
        Some(Ok(_)) => RESPONSE,
        Some(Err(_)) => REFUSED,
    }
}

fn observe(trace: &mut Trace, reference: Outcome, candidate: Outcome) {
    trace.words(&[status(&reference), status(&candidate)]);
    for outcome in [reference, candidate].into_iter().flatten() {
        trace.bytes(&serde_json::to_vec(&outcome).unwrap());
    }
}

#[test]
fn vesper_worker_matches_the_rust_worker_on_chorus_requests() {
    let scratch = tempfile::tempdir().unwrap();
    let rust = replica();
    let vesper = build::executable(scratch.path(), PACKAGE);
    let plan = client::trace::command()
        .env(CASE, PLAN)
        .output()
        .expect("generate Vesper replica scripts");
    assert!(
        plan.status.success(),
        "generate scripts: {}",
        String::from_utf8_lossy(&plan.stderr)
    );

    let mut trace = Trace::default();
    let mut input = &plan.stdout[..];
    let nodes = u32::try_from(word(&mut input)).unwrap();
    let steps = word(&mut input);
    trace.words(&[nodes.into(), steps]);
    while !input.is_empty() {
        let seed = word(&mut input);
        trace.words(&[seed]);
        let base = scratch.path().join(seed.to_string());
        let mut reference = Cluster::start(&rust, &base.join("rust"), nodes);
        let mut candidate = Cluster::start(&vesper, &base.join("vesper"), nodes);
        for id in 0..nodes as usize {
            for cluster in [&reference, &candidate] {
                // Ignore only the process id in the first message.
                let hello = cluster.workers[id].hello.as_array().unwrap();
                let [_pid, created, tail] = &hello[..] else {
                    panic!("invalid worker greeting: {hello:?}");
                };
                trace.bytes(&serde_json::to_vec(&(created, tail)).unwrap());
            }
        }
        for _ in 0..steps {
            let step = std::array::from_fn(|_| word(&mut input));
            trace.words(&step);
            observe(&mut trace, reference.step(step), candidate.step(step));
        }
        for id in 0..nodes as usize {
            observe(&mut trace, reference.shutdown(id), candidate.shutdown(id));
        }
    }
    trace.verdict(WORKERS);
}
