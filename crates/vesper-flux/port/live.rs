//! Manual, loopback-only interop of Vesper's encrypted channel, SASL
//! and Kafka codecs against Apache Kafka.
//! The Java classpath comes from the Apache binary release used by
//! tests/kafka.rs. The broker, credentials and certificate live for one test.
extern crate vesper_crypto_sys;
extern crate vesper_flux; // links the existing Flux port and its hash objects

#[rustfmt::skip]
#[path = "binding.rs"]
mod wire;

use channel::vesper__flux_2auth__Mechanism as Mechanism;
use rcgen::{CertificateParams, KeyPair};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const USER: &str = "alice";
const PASSWORD: &str = "alice-secret";
const HOST: &str = "localhost";
const LOOPBACK: &str = "127.0.0.1";
const CLIENT_ID: &[u8] = b"flux-native";
const PLAIN: &str = "PLAIN";
const SHA256: &str = "SCRAM-SHA-256";
const SHA512: &str = "SCRAM-SHA-512";
const CREATE_VERSION: i64 = 4;
const METADATA_VERSION: i64 = 8;
const FIND_COORDINATOR_VERSION: i64 = 2;
const INIT_PRODUCER_VERSION: i64 = 1;
const TRANSACTION_TIMEOUT_MS: i64 = 30_000;
const TRANSACTION_COORDINATOR: i64 = 1;
const GROUP_COORDINATOR: i64 = 0;
const OFFSET_FETCH_VERSION: i64 = 7;
const GROUP_REGISTRATION: i64 = -1;
const GROUP_SESSION_MS: i64 = 30_000;
const GROUP_REBALANCE_MS: i64 = 30_000;
const DISCOVERY_ID: i64 = 1;
const METADATA_KEY: i64 = 3;
const UNSUPPORTED_VERSION: i16 = i16::MAX;
const VERSION_AT: usize = size_of::<i32>() + size_of::<i16>();
const ROUNDS_LIMIT: u64 = 65536;
const TIMEOUT_MS: i32 = 15000;
const START_TIMEOUT: Duration = Duration::from_secs(90);
const PROBE_DELAY: Duration = Duration::from_millis(250);
const MAX_FRAME: usize = 1 << 20;
const PRODUCE_VERSION: i64 = 8;
const FETCH_VERSION: i64 = 11;
const PARTITION: i64 = 0;
const GZIP: i64 = 1;
const SNAPPY: i64 = 2;
const LZ4: i64 = 3;
const ZSTD: i64 = 4;
const BATCH_HEADER_BYTES: usize = 61;
const FETCH_DATA: usize = 4;
const FETCH_LEN: usize = 5;
const BATCH_CRC: usize = 4;
const COMPUTED_CRC: usize = 11;
const CURSOR_WORDS: usize = 3;
const RECORD_WORDS: usize = 7;
const VALUE_AT: usize = 4;
const VALUE_LENGTH: usize = 5;
const RECORD_OVERHEAD: usize = 64;

struct Broker {
    child: Child,
    port: u16,
    cert: Vec<u8>,
    public_key: Vec<u8>,
    _dir: tempfile::TempDir,
}

impl Drop for Broker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn start() -> Broker {
    let home = std::env::var("VESPER_KAFKA_HOME")
        .expect("set VESPER_KAFKA_HOME to the Apache Kafka distribution");
    let dir = tempfile::tempdir().unwrap();
    let key = KeyPair::generate().unwrap();
    let cert = CertificateParams::new(vec![HOST.into()])
        .unwrap()
        .self_signed(&key)
        .unwrap();
    let pem = dir.path().join("server.pem");
    std::fs::write(&pem, format!("{}{}", key.serialize_pem(), cert.pem())).unwrap();
    let listeners = [(); 3].map(|_| TcpListener::bind((LOOPBACK, 0)).unwrap());
    let [plain, controller, port] = listeners.each_ref().map(|s| s.local_addr().unwrap().port());
    let props = dir.path().join("server.properties");
    let logs = dir.path().join("logs");
    std::fs::write(&props, format!("process.roles=broker,controller
node.id=1
controller.quorum.voters=1@{LOOPBACK}:{controller}
listeners=PLAINTEXT://{LOOPBACK}:{plain},SASL_SSL://{LOOPBACK}:{port},CONTROLLER://{LOOPBACK}:{controller}
advertised.listeners=PLAINTEXT://{LOOPBACK}:{plain},SASL_SSL://{LOOPBACK}:{port}
controller.listener.names=CONTROLLER
inter.broker.listener.name=PLAINTEXT
listener.security.protocol.map=CONTROLLER:PLAINTEXT,PLAINTEXT:PLAINTEXT,SASL_SSL:SASL_SSL
ssl.keystore.type=PEM
ssl.keystore.location={}
sasl.enabled.mechanisms={PLAIN},{SHA256},{SHA512}
listener.name.sasl_ssl.plain.sasl.jaas.config=org.apache.kafka.common.security.plain.PlainLoginModule required user_{USER}=\"{PASSWORD}\";
listener.name.sasl_ssl.scram-sha-256.sasl.jaas.config=org.apache.kafka.common.security.scram.ScramLoginModule required;
listener.name.sasl_ssl.scram-sha-512.sasl.jaas.config=org.apache.kafka.common.security.scram.ScramLoginModule required;
log.dirs={}
num.partitions=1
transaction.state.log.replication.factor=1
transaction.state.log.min.isr=1
transaction.state.log.num.partitions=3
offsets.topic.replication.factor=1
offsets.topic.num.partitions=3
group.initial.rebalance.delay.ms=0
auto.create.topics.enable=false
", pem.display(), logs.display())).unwrap();
    let java = || {
        let mut cmd = Command::new("java");
        cmd.current_dir(dir.path())
            .args(["-Xmx512m", "-cp", &format!("{home}/libs/*")]);
        cmd
    };
    let status = java()
        .args([
            "kafka.tools.StorageTool",
            "format",
            "-t",
            "q1Sh-9_ISia_zwGINzRvyQ",
            "-c",
        ])
        .arg(&props)
        .args([
            "--add-scram",
            &format!("{SHA256}=[name={USER},password={PASSWORD}]"),
            "--add-scram",
            &format!("{SHA512}=[name={USER},password={PASSWORD}]"),
        ])
        .stdout(Stdio::null())
        .status()
        .unwrap();
    assert!(status.success());
    drop(listeners);
    let child = java()
        .arg("kafka.Kafka")
        .arg(props)
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let mut broker = Broker {
        child,
        port,
        cert: cert.der().to_vec(),
        public_key: key.public_key_raw().to_vec(),
        _dir: dir,
    };
    let deadline = Instant::now() + START_TIMEOUT;
    while TcpStream::connect((LOOPBACK, port)).is_err() {
        assert!(
            broker.child.try_wait().unwrap().is_none(),
            "Kafka exited early"
        );
        assert!(Instant::now() < deadline, "waiting for Kafka");
        std::thread::sleep(PROBE_DELAY);
    }
    broker
}

struct Connection {
    channel: channel::Channel,
}

impl Drop for Connection {
    fn drop(&mut self) {
        channel::channel_close(&mut self.channel);
    }
}

impl Connection {
    fn open(broker: &Broker, routes: &mut client::Client, node: i64, mode: Mechanism) -> Self {
        let mut host = Vec::new();
        let port = client::client_endpoint(routes, node, &mut host).unwrap();
        assert_eq!(host, LOOPBACK.as_bytes());
        assert_eq!(port, i64::from(broker.port));
        let ip = std::str::from_utf8(&host)
            .unwrap()
            .parse::<std::net::Ipv4Addr>()
            .unwrap();
        let channel = channel::channel_dial(
            &ip.octets(),
            u16::try_from(port).unwrap(),
            0,
            TIMEOUT_MS,
            HOST.as_bytes(),
            &broker.cert,
            &broker.public_key,
        )
        .unwrap();
        let mut conn = Self { channel };
        let count = channel::channel_negotiate(
            &mut conn.channel,
            DISCOVERY_ID,
            CLIENT_ID,
            MAX_FRAME as u64,
        )
        .unwrap();
        assert!(count > 0);
        // Local rejection must leave the connection usable for SASL.
        let mut invalid =
            wire::kw_req_metadata(METADATA_VERSION, conn.channel.next_id(), CLIENT_ID, b"test")
                .unwrap();
        invalid[VERSION_AT..VERSION_AT + size_of::<i16>()]
            .copy_from_slice(&UNSUPPORTED_VERSION.to_be_bytes());
        assert_eq!(
            channel::channel_call(&mut conn.channel, &invalid, MAX_FRAME as u64),
            Err(channel::ChannelError::UnsupportedApiVersion {
                key: METADATA_KEY,
                version: i64::from(UNSUPPORTED_VERSION)
            })
        );
        let stale =
            wire::kw_req_metadata(METADATA_VERSION, DISCOVERY_ID, CLIENT_ID, b"test").unwrap();
        assert!(matches!(
            conn.channel.request(&stale, MAX_FRAME as u64),
            Err(channel::ChannelError::ChannelWire {
                error: channel::vesper__flux_2wire__KwErr::WireProtocol(_)
            })
        ));
        assert_eq!(conn.channel.next_id(), DISCOVERY_ID + 1);
        conn.authenticate(mode);
        client::client_connection(routes, node, true).unwrap();
        conn
    }

    fn establish(broker: &Broker, routes: &mut client::Client, node: i64, mode: Mechanism) -> Self {
        let mut host = Vec::new();
        let port = client::client_endpoint(routes, node, &mut host).unwrap();
        assert_eq!(host, LOOPBACK.as_bytes());
        assert_eq!(port, i64::from(broker.port));
        let ip = std::str::from_utf8(&host)
            .unwrap()
            .parse::<std::net::Ipv4Addr>()
            .unwrap();
        let mut endpoints = channel::endpoints_new();
        // A refused address must not consume the whole connect budget.
        endpoints
            .add(&std::net::Ipv6Addr::LOCALHOST.octets(), 0, 0)
            .unwrap();
        endpoints.add(&ip.octets(), broker.port, 0).unwrap();
        let channel = channel::channel_connect(
            &endpoints,
            TIMEOUT_MS,
            HOST.as_bytes(),
            &broker.cert,
            &broker.public_key,
            CLIENT_ID,
            Some(mode),
            USER.as_bytes(),
            PASSWORD.as_bytes(),
            ROUNDS_LIMIT,
            MAX_FRAME as u64,
        )
        .unwrap();
        assert!(channel.as_ref().negotiated());
        assert!(!channel.as_ref().versions().is_empty());
        client::client_connection(routes, node, true).unwrap();
        Self { channel }
    }

    fn call<E: std::fmt::Debug>(
        &mut self,
        request: impl FnOnce(i64) -> Result<Vec<u8>, E>,
    ) -> Vec<u8> {
        let bytes = request(self.channel.next_id()).unwrap();
        self.channel.request(&bytes, MAX_FRAME as u64).unwrap()
    }

    fn authenticate(&mut self, mechanism: Mechanism) {
        let initial = self.channel.next_id();
        let last = channel::channel_authenticate(
            &mut self.channel,
            mechanism,
            initial,
            CLIENT_ID,
            USER.as_bytes(),
            PASSWORD.as_bytes(),
            ROUNDS_LIMIT,
            MAX_FRAME as u64,
        )
        .unwrap();
        let additional_requests = match mechanism {
            Mechanism::Plain => 1,
            Mechanism::Scram256 | Mechanism::Scram512 => 2,
        };
        assert_eq!(last, initial + additional_requests);
        assert_eq!(self.channel.next_id(), last + 1);
    }

    fn wait_leaders(&mut self, routes: &mut client::Client, topic: &[u8]) {
        let deadline = Instant::now() + START_TIMEOUT;
        let mut delay = 0;
        loop {
            let metadata =
                self.call(|corr| wire::kw_req_metadata(METADATA_VERSION, corr, CLIENT_ID, topic));
            delay = client::client_wait_leaders(
                routes,
                topic,
                &metadata,
                1,
                Instant::now() >= deadline,
                delay,
            )
            .unwrap();
            if delay == 0 {
                return;
            }
            std::thread::sleep(Duration::from_millis(delay));
        }
    }

    fn retry<T>(
        &mut self,
        routes: &mut client::Client,
        mut attempt: impl FnMut(
            &mut Self,
            &mut client::Client,
        ) -> Result<T, client::vesper__flux_2wire__KwErr>,
    ) -> T {
        let deadline = Instant::now() + START_TIMEOUT;
        let mut delay = 0;
        loop {
            match attempt(self, routes) {
                Ok(value) => return value,
                Err(client::vesper__flux_2wire__KwErr::BrokerCode { code, .. }) => {
                    delay = client::client_retry(
                        routes,
                        false,
                        code,
                        Instant::now() >= deadline,
                        delay,
                    );
                    assert!(delay > 0, "permanent Kafka error {code}");
                    std::thread::sleep(Duration::from_millis(delay));
                }
                Err(error) => panic!("unexpected response {error:?}"),
            }
        }
    }

    fn join(&mut self, routes: &mut client::Client, topic: &[u8], node: i64) -> client::Member {
        let mut member = client::group_new(
            topic,
            false,
            &[],
            GROUP_SESSION_MS,
            GROUP_REBALANCE_MS,
            topic,
            &[topic.len() as u64],
            &[PARTITION],
        )
        .unwrap();
        self.retry(routes, |conn, routes| {
            let body = conn.call(|corr| {
                wire::kw_req_find_coordinator(
                    FIND_COORDINATOR_VERSION,
                    corr,
                    CLIENT_ID,
                    topic,
                    GROUP_COORDINATOR,
                )
            });
            assert_eq!(
                client::client_found(routes, GROUP_COORDINATOR, topic, &body)?,
                node
            );
            let mut reply = conn.call(|corr| client::group_join(&mut member, corr, CLIENT_ID));
            let deadline = Instant::now() + START_TIMEOUT;
            while member.as_ref().joining() {
                assert!(Instant::now() < deadline, "member id challenge");
                let frame =
                    client::group_joined(&mut member, &reply, conn.channel.next_id(), CLIENT_ID)?;
                reply = conn.call(|_| Ok::<_, wire::KwErr>(frame));
            }
            client::group_synced(&mut member, &reply)
        });
        assert_eq!(member.as_ref().owned().to_vec(), [0]);
        let heartbeat = self.call(|corr| client::group_heartbeat(&member, corr, CLIENT_ID));
        client::group_heartbeat_ack(&mut member, &heartbeat).unwrap();
        assert_eq!(
            client::group_poll(&member, 0, None),
            Ok(client::GroupAction::PollRecords)
        );
        member
    }

    fn transactions(&mut self, routes: &mut client::Client, topic: &[u8], node: i64) {
        let member = self.join(routes, topic, node);
        let txn = topic;
        let mut producer = self.retry(routes, |conn, routes| {
            let lookup = conn.call(|corr| {
                wire::kw_req_find_coordinator(
                    FIND_COORDINATOR_VERSION,
                    corr,
                    CLIENT_ID,
                    txn,
                    TRANSACTION_COORDINATOR,
                )
            });
            let id = client::client_found(routes, TRANSACTION_COORDINATOR, txn, &lookup)?;
            assert_eq!(id, node);
            let init = conn.call(|corr| {
                wire::kw_req_init_producer(
                    INIT_PRODUCER_VERSION,
                    corr,
                    CLIENT_ID,
                    true,
                    txn,
                    TRANSACTION_TIMEOUT_MS,
                )
            });
            client::producer_init(true, txn, &init)
        });
        let mut start = 0;
        for commit in [false, true] {
            client::producer_begin(&mut producer).unwrap();
            self.retry(routes, |conn, _| {
                let reply = conn.call(|corr| {
                    client::producer_add_partition(&producer, corr, CLIENT_ID, topic, PARTITION)
                });
                client::producer_registered(&mut producer, topic, PARTITION, &reply)
            });
            let value: &[u8] = if commit { b"committed" } else { b"aborted" };
            let ts = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_millis() as i64;
            let mut raw = vec![0; value.len() + RECORD_OVERHEAD];
            let n = wire::kw_encode_records(
                value,
                &[ts, -1, value.len() as i64, 0],
                &[],
                1,
                ts,
                &mut raw,
            );
            raw.truncate(n as usize);
            let packed = wire::kw_gzip_encode(&raw);
            let batch =
                client::producer_prepare(&mut producer, topic, PARTITION, &packed, GZIP, 1, ts, ts)
                    .unwrap();
            let mut deliver = || {
                let reply = self.call(|corr| {
                    client::producer_deliver(&producer, corr, CLIENT_ID, topic, PARTITION, &batch)
                });
                client::producer_ack(&mut producer, &reply, PARTITION).unwrap()
            };
            let first = deliver();
            assert!(first >= 0);
            if !commit {
                start = first;
            }
            let duplicate = deliver();
            assert!(duplicate == first || duplicate == -1);
            self.retry(routes, |conn, _| {
                let reply = conn
                    .call(|corr| client::producer_add_offsets(&producer, corr, CLIENT_ID, topic));
                client::producer_registered(&mut producer, topic, GROUP_REGISTRATION, &reply)
            });
            self.retry(routes, |conn, _| {
                let reply = conn.call(|corr| {
                    client::group_commit(
                        &producer,
                        &member,
                        corr,
                        CLIENT_ID,
                        topic,
                        &[topic.len() as u64, 0],
                        &[PARTITION, first + 1],
                    )
                });
                client::producer_complete(&mut producer, &reply, true)
            });
            self.retry(routes, |conn, _| {
                let reply =
                    conn.call(|corr| client::producer_end(&mut producer, corr, CLIENT_ID, commit));
                client::producer_complete(&mut producer, &reply, false)
            });
            assert!(!producer.as_ref().active());
            let deadline = Instant::now() + START_TIMEOUT;
            loop {
                let reply = self.call(|corr| {
                    wire::kw_req_offset_fetch(
                        OFFSET_FETCH_VERSION,
                        corr,
                        CLIENT_ID,
                        topic,
                        topic,
                        &[PARTITION],
                    )
                });
                match wire::kw_resp_offset_fetch(&reply) {
                    Ok(offsets) if commit => {
                        assert_eq!(&offsets[..2], &[PARTITION, first + 1]);
                        break;
                    }
                    Ok(offsets) => {
                        assert!(offsets.is_empty());
                        break;
                    }
                    Err(wire::KwErr::Code { code, .. }) => {
                        let delay = client::client_retry(
                            routes,
                            false,
                            code,
                            Instant::now() >= deadline,
                            0,
                        );
                        assert!(delay > 0, "OffsetFetch code {code}");
                        std::thread::sleep(Duration::from_millis(delay));
                    }
                    Err(error) => panic!("OffsetFetch {error:?}"),
                }
            }
        }
        let left = self.call(|corr| client::group_leave(&member, corr, CLIENT_ID));
        wire::kw_resp_code(&left).unwrap();
        // Read through the abort marker to a later committed batch from
        // the same producer. Hidden records and markers still advance end.
        let deadline = Instant::now() + START_TIMEOUT;
        let stable = loop {
            let body = self.call(|corr| {
                wire::kw_req_fetch(
                    FETCH_VERSION,
                    corr,
                    CLIENT_ID,
                    topic,
                    PARTITION,
                    start,
                    MAX_FRAME as i64,
                    true,
                )
            });
            let result = client::client_fetch(&body, PARTITION, MAX_FRAME as u64, true).unwrap();
            let view = result.as_ref();
            if view.has_end()
                && view.last_stable() == view.high_watermark()
                && view.end() == view.high_watermark()
            {
                break body;
            }
            assert!(Instant::now() < deadline, "waiting for transaction markers");
            std::thread::sleep(PROBE_DELAY);
        };
        for committed in [true, false] {
            let result =
                client::client_fetch(&stable, PARTITION, MAX_FRAME as u64, committed).unwrap();
            let rows = result.as_ref().records().to_vec();
            let data = result.as_ref().payload().to_vec();
            let (records, remainder) = rows.as_chunks::<RECORD_WORDS>();
            assert!(remainder.is_empty());
            let values: Vec<_> = records
                .iter()
                .map(|row| {
                    let at = row[VALUE_AT] as usize;
                    &data[at..at + row[VALUE_LENGTH] as usize]
                })
                .collect();
            if committed {
                assert_eq!(values, [b"committed"]);
            } else {
                assert_eq!(values, [b"aborted".as_slice(), b"committed"]);
            }
        }
    }

    fn round_trip(&mut self, topic: &[u8], codec: i64, offset: i64) {
        let value = topic.repeat(10000);
        let ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_millis() as i64;
        let meta = [ts, -1, value.len() as i64, 0];
        let mut raw = vec![0; value.len() + RECORD_OVERHEAD];
        let n = wire::kw_encode_records(&value, &meta, &[], 1, ts, &mut raw);
        raw.truncate(n as usize);
        let packed = match codec {
            GZIP => wire::kw_gzip_encode(&raw),
            SNAPPY => wire::kw_snappy_encode(&raw),
            LZ4 => wire::kw_lz4_encode(&raw),
            ZSTD => wire::kw_zstd_encode(&raw).unwrap(),
            _ => unreachable!(),
        };
        let batch = wire::kw_batch_frame(&packed, codec, 1, ts, ts, -1, -1, -1).unwrap();
        let body = self.call(|corr| {
            wire::kw_req_produce(
                PRODUCE_VERSION,
                corr,
                CLIENT_ID,
                false,
                &[],
                topic,
                PARTITION,
                &batch,
            )
        });
        let result = wire::kw_resp_produce(&body, PARTITION).unwrap();
        // Present, no error, expected base offset.
        assert_eq!(&result[..3], &[1, 0, offset]);
        let body = self.call(|corr| {
            wire::kw_req_fetch(
                FETCH_VERSION,
                corr,
                CLIENT_ID,
                topic,
                PARTITION,
                offset,
                MAX_FRAME as i64,
                false,
            )
        });
        let fetch = wire::kw_resp_fetch(&body, PARTITION);
        let start = fetch[FETCH_DATA] as usize;
        let batch = &body[start..start + fetch[FETCH_LEN] as usize];
        let header = wire::kw_batch_head(batch, 0);
        assert_eq!(header[BATCH_CRC], header[COMPUTED_CRC]);
        let payload = &batch[BATCH_HEADER_BYTES..];
        let decoded = match codec {
            GZIP => wire::kw_gzip_decode(payload, n),
            SNAPPY => wire::kw_snappy_decode(payload, n),
            LZ4 => wire::kw_lz4_decode(payload, n),
            ZSTD => wire::kw_zstd_decode(payload, n),
            _ => unreachable!(),
        }
        .unwrap();
        assert_eq!(decoded, raw);
        let received = client::client_fetch(&body, PARTITION, n, false).unwrap();
        assert_eq!(received.as_ref().payload().to_vec(), raw);
        assert_eq!(received.as_ref().end(), offset + 1);
        let mut record = [0; RECORD_WORDS];
        let status = wire::kw_decode_records(
            &decoded,
            1,
            offset,
            ts,
            0,
            &mut [0; CURSOR_WORDS],
            &mut record,
            &mut [],
            &mut [-1],
        );
        assert_eq!(status, 0);
        let start = record[VALUE_AT] as usize;
        assert_eq!(
            &decoded[start..start + record[VALUE_LENGTH] as usize],
            value
        );
    }
}

#[test]
fn native_sasl_ssl_against_apache_kafka() {
    let broker = start();
    for (mechanism, mode) in [
        (PLAIN, Mechanism::Plain),
        (SHA256, Mechanism::Scram256),
        (SHA512, Mechanism::Scram512),
    ] {
        let mut routes = client::client_new();
        let bootstrap =
            client::client_bootstrap(&mut routes, LOOPBACK.as_bytes(), broker.port.into());
        assert_eq!(client::client_candidates(&routes), [bootstrap]);
        let mut conn = Connection::open(&broker, &mut routes, bootstrap, mode);
        // Start at the signed boundary and exercise a negative ID on the wire.
        let count = channel::channel_negotiate(
            &mut conn.channel,
            i64::from(i32::MAX),
            CLIENT_ID,
            MAX_FRAME as u64,
        )
        .unwrap();
        assert!(count > 0);
        assert_eq!(conn.channel.next_id(), i64::from(i32::MIN));
        let created = conn.call(|corr| {
            wire::kw_req_create_topic(CREATE_VERSION, corr, CLIENT_ID, mechanism.as_bytes(), 1)
        });
        wire::kw_resp_create_topic(&created).unwrap();
        let topic = mechanism.as_bytes();
        conn.wait_leaders(&mut routes, topic);
        assert_eq!(client::client_partitions(&routes, topic), 1);
        let leader = client::client_leader(&routes, topic, PARTITION).unwrap();
        // Lose the bootstrap stream after discovery. I/O recovery clears
        // routes but retains learned broker addresses for reconnection.
        drop(conn);
        let delay = client::client_retry(&mut routes, true, 0, false, 0);
        assert!(delay > 0);
        std::thread::sleep(Duration::from_millis(delay));
        assert_eq!(client::client_candidates(&routes), [leader, bootstrap]);
        let mut conn = Connection::open(&broker, &mut routes, leader, mode);
        let next_id = conn.channel.next_id();
        conn.wait_leaders(&mut routes, topic);
        assert_eq!(
            client::client_leader(&routes, topic, PARTITION),
            Some(leader)
        );
        drop(conn);
        client::client_connection(&mut routes, leader, false).unwrap();
        let mut conn = Connection::establish(&broker, &mut routes, leader, mode);
        assert_eq!(conn.channel.next_id(), next_id);
        conn.wait_leaders(&mut routes, topic);
        for (offset, codec) in [GZIP, SNAPPY, LZ4, ZSTD].into_iter().enumerate() {
            conn.round_trip(mechanism.as_bytes(), codec, offset as i64);
        }
        conn.transactions(&mut routes, topic, leader);
        eprintln!(
            "Apache Kafka accepted native {mechanism}, discovery, reconnect, four compressed Produce/Fetch pairs, duplicate delivery, abort and commit"
        );
    }
}
