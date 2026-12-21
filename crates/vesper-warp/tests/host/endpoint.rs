//! End-to-end §35.3 path: two Warp endpoints over vesper-warp-umem's
//! software NIC.

#[path = "sample.rs"]
pub mod sample;

#[path = "../support/mod.rs"]
mod support;

use support::*;
use vesper_warp::endpoint::{
    CidLookup, Discard, DropReason, Echo, EndpointConfig, RxOutcome, StreamMode,
};
use vesper_warp_crypto::CryptoError;
use vesper_warp_umem::XdpNic;

fn config() -> EndpointConfig {
    EndpointConfig {
        initial_rtt_ns: 20 * MS,
        // The raw path: the Responder sees STREAM frames.
        stream_mode: StreamMode::Raw,
        ..EndpointConfig::default()
    }
}

/// Every chunk is back on the fill ring or free list, or on its way: no
/// frame is held by the application and none leaked.
fn assert_umem_clean<R: vesper_warp::endpoint::Responder>(e: &mut Endpoint<R>) {
    let census = e.xsk_mut().census();
    sample::sample("app rx", &(census.app_rx));
    sample::sample("app tx", &(census.app_tx));
    sample::sample("leaked", &(census.leaked));
    sample::sample("owners", &(e.xsk().leaked_owners()));
    sample::sample("orphans", &(e.stats().leases_orphaned));
    sample::sample("abandoned", &(e.stats().tx_abandoned));
}

#[test]
fn stream_is_echoed_and_acknowledged_end_to_end() {
    sample::collect(
        "endpoint/stream_is_echoed_and_acknowledged_end_to_end",
        || {
            let mut p = Pair::new(config(), Discard::default(), Echo::default());
            let msg = b"hello, warp";
            let pn = p
                .client
                .send_stream(p.c_conn, 0, 0, msg, false, p.now)
                .unwrap();
            sample::sample("number", &(pn));
            sample::sample("settled", &(p.settle(50)));

            // The server authenticated the packet, echoed it in the same frame and
            // the client got the echo.
            sample::pair(
                "echoed",
                &(p.server.app().echoed_bytes),
                &(msg.len() as u64),
            );
            sample::pair(
                "received",
                &(p.client.app().received_bytes),
                &(msg.len() as u64),
            );
            let s = p.server.stats();
            let c = p.client.stats();
            sample::sample("server rx", &(s.rx_processed));
            sample::sample("replies", &(s.replies));
            sample::sample("client rx", &(c.rx_processed));
            sample::sample("acks", &(c.ack_only_sent));
            sample::sample("dropped", &(s.rx_dropped + c.rx_dropped));

            // Leases: both ack-eliciting packets were parked and retired on ACK.
            sample::sample("client parked", &(c.leases_parked));
            sample::sample("client retired", &(c.leases_retired_acked));
            sample::sample("server parked", &(s.leases_parked));
            sample::sample("server retired", &(s.leases_retired_acked));
            sample::sample("lost", &(s.packets_lost + c.packets_lost));

            // The tile, recovery and BBR agree after the exchange.
            for (e_tile, rtt) in [
                (p.client.connection(p.c_conn).unwrap(), true),
                (p.server.connection(p.s_conn).unwrap(), true),
            ] {
                sample::sample("tile", &(e_tile.tile.bytes_in_flight));
                sample::sample("recovery", &(e_tile.recovery.bytes_in_flight()));
                sample::sample("controller", &(e_tile.cc.controller().bytes_in_flight()));
                sample::sample("snapshots", &(e_tile.cc.snapshots_held()));
                sample::pair("sample", &(e_tile.recovery.rtt().has_sample()), &(rtt));
                sample::sample("delivered", &(e_tile.cc.controller().delivered_bytes() > 0));
                sample::pair(
                    "window",
                    &(e_tile.tile.cwnd_bytes),
                    &(e_tile.cc.cwnd_bytes()),
                );
                sample::pair("minimum RTT", &(e_tile.tile.bbr_min_rtt_ns), &(u64::MAX));
            }
            let ct = p.client.connection(p.c_conn).unwrap().tile;
            let st = p.server.connection(p.s_conn).unwrap().tile;
            sample::sample("client next", &(ct.next_tx_pn));
            sample::sample("client largest", &(ct.largest_rx_pn));
            sample::sample("server next", &(st.next_tx_pn));
            sample::sample("server largest", &(st.largest_rx_pn));
            // The client sent just before the first step delivered it; the echo
            // arrived one step (one wire delay) later.
            let rtt = p
                .client
                .connection(p.c_conn)
                .unwrap()
                .recovery
                .rtt()
                .latest_ns();
            sample::pair("RTT", &(rtt), &(p.delay_ns));

            assert_umem_clean(&mut p.client);
            assert_umem_clean(&mut p.server);
        },
    )
}

#[test]
fn bulk_stream_is_paced_through_the_launch_queue() {
    sample::collect(
        "endpoint/bulk_stream_is_paced_through_the_launch_queue",
        || {
            let mut p = Pair::new(config(), Discard::default(), Echo::default());
            let chunk = [7u8; 1000];
            let mut offset = 0u64;
            let mut sent = 0u64;
            let mut rounds = 0;
            while sent < 300 && rounds < 10_000 {
                rounds += 1;
                // Send while BBR's window allows, then let the network move.
                while sent < 300 {
                    match p
                        .client
                        .send_stream(p.c_conn, 0, offset, &chunk, false, p.now)
                    {
                        Ok(_) => {
                            offset += chunk.len() as u64;
                            sent += 1;
                        }
                        Err(vesper_warp::endpoint::WarpError::CwndLimited) => break,
                        Err(e) => panic!("{e:?}"),
                    }
                }
                p.step();
            }
            sample::sample("sent", &(sent));
            let settled = p.settle(2_000);
            sample::sample("settled", &(settled));
            sample::pair("echoed", &(p.server.app().echoed_bytes), &(300 * 1000));
            sample::pair("received", &(p.client.app().received_bytes), &(300 * 1000));

            let c = p.client.stats();
            sample::sample("queued", &(c.launch_queued > 0));
            sample::pair("launched", &(c.launch_queued), &(c.launch_released));
            sample::sample("lost", &(c.packets_lost));
            // Departure times leave the NIC in non-decreasing order for the
            // paced (stream) packets; ACK-only packets are not paced.
            let mut last = 0;
            for &(_, edt) in &p.client.tap().log {
                sample::sample("order", &(edt >= last || edt == 0));
                last = last.max(edt);
            }
            let bbr = p
                .client
                .connection(p.c_conn)
                .unwrap()
                .cc
                .controller()
                .clone();
            sample::sample("rounds", &(bbr.round_count() > 1));
            sample::sample("bandwidth", &(bbr.max_bw() > 0));
            sample::sample("remaining", &(bbr.bytes_in_flight()));
            let tile = p.client.connection(p.c_conn).unwrap().tile;
            sample::pair("tile rate", &(tile.bbr_bw_bytes_per_sec), &(bbr.max_bw()));
            assert_umem_clean(&mut p.client);
            assert_umem_clean(&mut p.server);
        },
    )
}

#[test]
fn lost_echo_is_recovered_by_pto_and_reported() {
    sample::collect(
        "endpoint/lost_echo_is_recovered_by_pto_and_reported",
        || {
            let mut p = Pair::new(config(), Discard::default(), Echo::default());
            p.server.tap_mut().drop_pn = Some(0);
            p.client
                .send_stream(p.c_conn, 0, 0, b"first", false, p.now)
                .unwrap();
            // The echo (server pn 0) vanishes; the client's packet is acknowledged
            // by nothing either, so both sides hit PTO.
            sample::sample("settled", &(p.settle(400)));
            let s = p.server.stats();
            sample::sample("dropped", &(p.server.tap().dropped));
            sample::sample("probe timeout", &(s.pto_fired > 0));
            sample::sample("sent", &(s.probes_sent > 0));
            sample::sample("lost", &(s.packets_lost));
            sample::sample("leases", &(s.leases_retired_lost));
            sample::sample("reports", &(p.server.app().lost_packets));
            // Data loss is reported, not retransmitted (no stream layer).
            sample::sample("received", &(p.client.app().received_bytes));
            let sc = p.server.connection(p.s_conn).unwrap();
            sample::sample("remaining", &(sc.recovery.bytes_in_flight()));
            sample::sample("flight", &(sc.cc.controller().bytes_in_flight()));
            sample::sample("bytes", &(sc.cc.controller().lost_bytes() > 0));
            assert_umem_clean(&mut p.client);
            assert_umem_clean(&mut p.server);
        },
    )
}

#[test]
fn bad_packets_are_dropped_and_their_frames_recycled() {
    sample::collect(
        "endpoint/bad_packets_are_dropped_and_their_frames_recycled",
        || {
            let mut p = Pair::new(config(), Discard::default(), Echo::default());
            p.client
                .send_stream(p.c_conn, 0, 0, b"payload", false, p.now)
                .unwrap();
            p.client.poll(p.now).unwrap();
            let mut buf = [0u8; 2048];
            let n = p.client.tap_mut().pop_into(&mut buf).unwrap();
            let good = buf[..n].to_vec();

            let deliver = |p: &mut Pair<Discard, Echo>, bytes: &[u8]| {
                p.server.xsk_mut().backend_mut().deliver(bytes);
                p.server.poll_and_step_quic_rx_one(p.now).unwrap()
            };
            // A flipped ciphertext byte fails authentication.
            let mut tampered = good.clone();
            *tampered.last_mut().unwrap() ^= 1;
            sample::pair(
                "changed",
                &(deliver(&mut p, &tampered)),
                &(RxOutcome::Dropped(DropReason::Crypto(CryptoError::AuthenticationFailed))),
            );
            // An unknown connection ID.
            let mut stranger = good.clone();
            stranger[1] ^= 0xff;
            sample::pair(
                "stranger",
                &(deliver(&mut p, &stranger)),
                &(RxOutcome::Dropped(DropReason::UnknownCid)),
            );
            // A long header (no handshake support).
            let mut long = good.clone();
            long[0] |= 0x80;
            sample::sample(
                "long",
                &(matches!(deliver(&mut p, &long), RxOutcome::Dropped(_))),
            );
            // The genuine packet, then a replay of it.
            sample::sample(
                "valid",
                &(matches!(
                    deliver(&mut p, &good),
                    RxOutcome::Processed {
                        pn: 0,
                        replied: true,
                        ..
                    }
                )),
            );
            sample::sample(
                "duplicate",
                &(matches!(
                    deliver(&mut p, &good),
                    RxOutcome::Dropped(DropReason::Duplicate(_))
                )),
            );
            let s = p.server.stats();
            sample::sample("drops", &(s.rx_dropped));
            sample::sample("crypto", &(s.rx_dropped_crypto));
            sample::sample("unknown cid", &(s.rx_dropped_unknown_cid));
            sample::sample("processed", &(s.rx_processed));
            let opener_failures = p
                .server
                .connection(p.s_conn)
                .unwrap()
                .keys
                .unwrap()
                .authentication_failures();
            sample::sample("failed", &(opener_failures));
            assert_umem_clean(&mut p.server);
        },
    )
}

#[test]
fn tile_scan_lookup_routes_like_the_hash_index() {
    sample::collect(
        "endpoint/tile_scan_lookup_routes_like_the_hash_index",
        || {
            let cfg = EndpointConfig {
                cid_lookup: CidLookup::TileScan,
                ..config()
            };
            let mut p = Pair::new(cfg, Discard::default(), Echo::default());
            p.client
                .send_stream(p.c_conn, 4, 0, b"tiles", true, p.now)
                .unwrap();
            sample::sample("settled", &(p.settle(50)));
            sample::sample("received", &(p.client.app().received_bytes));
        },
    )
}

#[test]
fn many_connections_share_one_endpoint() {
    sample::collect("endpoint/many_connections_share_one_endpoint", || {
        let mut server = endpoint(config(), Echo::default());
        let mut client = endpoint(config(), Discard::default());
        let mut pairs = Vec::new();
        for i in 0..40u8 {
            let c_cid = [b'c', 0, 0, 0, 0, 0, 0, i];
            let s_cid = [b's', 0, 0, 0, 0, 0, 0, i];
            let c = client
                .open_connection(&c_cid, &s_cid, client_keys(), 0)
                .unwrap();
            let s = server
                .open_connection(&s_cid, &c_cid, server_keys(), 0)
                .unwrap();
            pairs.push((c, s));
        }
        let mut now = 0;
        for (i, &(c, _)) in pairs.iter().enumerate() {
            client
                .send_stream(c, 0, 0, &[i as u8; 32], false, now)
                .unwrap();
        }
        let mut buf = [0u8; 2048];
        for _ in 0..20 {
            client.poll(now).unwrap();
            server.poll(now).unwrap();
            while let Some(n) = client.tap_mut().pop_into(&mut buf) {
                server.xsk_mut().backend_mut().deliver(&buf[..n]);
            }
            while let Some(n) = server.tap_mut().pop_into(&mut buf) {
                client.xsk_mut().backend_mut().deliver(&buf[..n]);
            }
            while server.poll_and_step_quic_rx_one(now).unwrap() != RxOutcome::Idle {}
            while client.poll_and_step_quic_rx_one(now).unwrap() != RxOutcome::Idle {}
            server.xsk_mut().backend_mut().step();
            client.xsk_mut().backend_mut().step();
            now += MS;
        }
        sample::pair("echoed", &(server.app().echoed_bytes), &(40 * 32));
        sample::pair("received", &(client.app().received_bytes), &(40 * 32));
        for &(_, s) in &pairs {
            let v = server.connection(s).unwrap();
            sample::sample("largest", &(v.tile.largest_rx_pn));
            sample::sample("next", &(v.tile.next_tx_pn));
        }
        // Closing one connection frees its slot; the rest keep working.
        let (c0, s0) = pairs[0];
        server.close_connection(s0, now).unwrap();
        sample::sample("closed", &(server.connection(s0).is_none()));
        client.send_stream(c0, 0, 32, b"late", false, now).unwrap();
        client.poll(now).unwrap();
        while let Some(n) = client.tap_mut().pop_into(&mut buf) {
            server.xsk_mut().backend_mut().deliver(&buf[..n]);
        }
        sample::pair(
            "poll",
            &(server.poll_and_step_quic_rx_one(now).unwrap()),
            &(RxOutcome::Dropped(DropReason::UnknownCid)),
        );
    })
}

#[test]
fn dropping_an_endpoint_with_work_outstanding_is_clean() {
    sample::collect(
        "endpoint/dropping_an_endpoint_with_work_outstanding_is_clean",
        || {
            let mut p = Pair::new(config(), Discard::default(), Echo::default());
            for i in 0..20 {
                p.client
                    .send_stream(p.c_conn, 0, i * 100, &[1; 100], false, p.now)
                    .unwrap();
            }
            sample::sample(
                "outstanding",
                &(p.client.parked_leases() + p.client.queued_launches() > 0),
            );
            let leaked_before = vesper_warp_wheel::leaked_timer_entries();
            drop(p);
            sample::pair(
                "timers",
                &(vesper_warp_wheel::leaked_timer_entries()),
                &(leaked_before),
            );
        },
    )
}

#[test]
fn rx_and_tx_frames_conserve_the_umem() {
    sample::collect("endpoint/rx_and_tx_frames_conserve_the_umem", || {
        let mut p = Pair::new(config(), Discard::default(), Echo::default());
        for i in 0..50 {
            p.client
                .send_stream(p.c_conn, 0, i * 10, &[3; 10], false, p.now)
                .unwrap();
            p.step();
        }
        sample::sample("settled", &(p.settle(200)));
        for e in [p.client.xsk_mut(), p.server.xsk_mut()] {
            let census = e.census();
            let frames = e.config().frame_count;
            sample::pair(
                "owned",
                &(census.free
                    + census.fill_posted
                    + census.app_rx
                    + census.app_tx
                    + census.tx_posted
                    + census.in_flight
                    + census.leaked),
                &(frames),
            );
            sample::sample("pending", &(census.in_flight + census.tx_posted));
            let _ = e.harvest_completions(0);
        }
    })
}
