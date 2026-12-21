//! A real loopback exchange for the endpoint-only dependency graph.
pub mod observations;

#[path = "../support/endpoint.rs"]
mod endpoint;

use vesper_prism_h3::{
    client::{ClientConnection, ClientEvent, ClientRequest},
    connection::{Event, H3Config, Response, ServerConnection},
    endpoint::{Cipher, binding},
};

const POLLS: usize = 512;
const BODY: &[u8] = &[0x47; 8_192];

#[test]
fn standalone_http3_after_resumption_and_migration() {
    crate::observations::collect(
        "endpoint_standalone/standalone_http3_after_resumption_and_migration",
        || {
            // Only this test runs in the binary. The generated Vesper counters
            // measure live sequences and boxes across the process.
            let before = binding::live_allocations();
            for cipher in [
                Cipher::Aes128Gcm,
                Cipher::Aes256Gcm,
                Cipher::ChaCha20Poly1305,
            ] {
                exchange(cipher, before);
                crate::observations::pair(
                    "allocation balance after disposal",
                    &binding::live_allocations(),
                    &before,
                );
            }
        },
    )
}

fn exchange(cipher: Cipher, before: i64) {
    let mut first = endpoint::Pair::new(cipher);
    crate::observations::ordering(
        "exchange.live allocations during exchange",
        &binding::live_allocations(),
        &before,
    );
    let resumed = first.reconnect(cipher, false);
    for mut pair in [first, resumed] {
        let mut client = ClientConnection::new(H3Config::default());
        let mut server = ServerConnection::new(H3Config::default());
        let mut sent = None;
        let mut received = false;
        for _ in 0..POLLS {
            client.poll(&mut pair.client);
            if sent.is_none() && client.peer_settings().is_some() {
                let request = ClientRequest {
                    method: "POST".into(),
                    body: BODY.to_vec(),
                    ..ClientRequest::get("warp.test", "/standalone")
                };
                sent = Some(client.send_request(&mut pair.client, &request).unwrap());
            }
            server.poll(&mut pair.server);
            if let Some(Event::Request(r)) = server.poll_event() {
                crate::observations::sample("exchange.request path", &r.head.path);
                crate::observations::bytes("exchange.request body", &r.body, BODY);
                let response = Response {
                    status: 200,
                    fields: vec![],
                    body: r.body,
                };
                let _ = r
                    .responder
                    .respond(&mut server, &mut pair.server, response)
                    .unwrap();
            }
            if let Some(ClientEvent::Response(r)) = client.poll_event() {
                crate::observations::pair("exchange.stream", &Some(r.stream_id), &sent);
                crate::observations::sample("exchange.response status", &r.head.status);
                crate::observations::bytes("exchange.response body", &r.body, BODY);
                received = true;
                break;
            }
            pair.step();
        }
        crate::observations::sample("exchange.response received", &received);
    }
}
