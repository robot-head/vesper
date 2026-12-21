//! Exercise the host API at each byte position around a word boundary.
pub mod client;
use client::Trace;
use vesper_prism::{
    Decoder, Error, Limits,
    response::{ConnectionPolicy, ResponseBuilder, ResponseContext, ResponseError, ResponseLimits},
    target::{Target, TargetError, TargetLimits},
};

/// Field lengths and the position of the byte under test.
const LENGTHS: [usize; 6] = [1, 7, 8, 9, 16, 21];

fn positions() -> impl Iterator<Item = (usize, usize)> {
    LENGTHS
        .into_iter()
        .flat_map(|len| (0..len).map(move |at| (len, at)))
}

fn builder() -> ResponseBuilder {
    ResponseBuilder::new(
        200,
        ResponseContext::Ordinary,
        ConnectionPolicy::KeepAlive,
        0,
        ResponseLimits::default(),
    )
    .unwrap()
}

#[test]
fn response_field_names_accept_exactly_tchar() {
    let mut record = Trace::default();
    for (len, at) in positions() {
        for b in 0..=u8::MAX {
            let mut name = vec![b'x'; len];
            name[at] = b;
            if let Ok(name) = String::from_utf8(name) {
                record.words(&[u64::from(builder().header(&name, b"v").is_ok())]);
            }
        }
    }
    record.verdict("byte_classes/response_field_names_accept_exactly_tchar");
}

#[test]
fn response_field_values_refuse_every_control_and_del() {
    let mut record = Trace::default();
    for (len, at) in positions() {
        for b in 0..=u8::MAX {
            let mut value = vec![b'v'; len];
            value[at] = b;
            let result = builder().header("x-test", &value);
            record.words(&[
                u64::from(result.is_ok()),
                u64::from(matches!(result, Err(ResponseError::InvalidHeaderValue))),
            ]);
        }
    }
    record.verdict("byte_classes/response_field_values_refuse_every_control_and_del");
}

fn decode(head: &[u8]) -> Result<(), Error> {
    let mut decoder = Decoder::new(Limits::default()).unwrap();
    decoder.push(head)?;
    decoder.end_input();
    decoder.next_request()?.expect("complete request");
    Ok(())
}

#[test]
fn request_field_names_and_values_follow_their_classes() {
    let mut record = Trace::default();
    for (len, at) in positions() {
        for b in 0..=u8::MAX {
            let mut name = vec![b'x'; len];
            name[at] = b;
            let mut head = b"GET / HTTP/1.1\r\nHost: example.test\r\n".to_vec();
            head.extend_from_slice(&name);
            head.extend_from_slice(b": v\r\n\r\n");
            let name_ok = decode(&head).is_ok();
            let mut value = vec![b'v'; len];
            value[at] = b;
            let mut head = b"GET / HTTP/1.1\r\nHost: example.test\r\nX-Test: ".to_vec();
            head.extend_from_slice(&value);
            head.extend_from_slice(b"\r\n\r\n");
            record.words(&[u64::from(name_ok), u64::from(decode(&head).is_ok())]);
        }
    }
    record.verdict("byte_classes/request_field_names_and_values_follow_their_classes");
}

#[test]
fn targets_accept_exactly_the_origin_form_bytes() {
    let mut record = Trace::default();
    for (len, at) in positions() {
        for b in 0..=u8::MAX {
            // Escapes and network-path references have separate grammar rules.
            if b == b'%' || (b == b'/' && at == 0) {
                continue;
            }
            let mut target = vec![b'p'; len + 1];
            target[0] = b'/';
            target[at + 1] = b;
            if let Ok(target) = String::from_utf8(target) {
                let parsed = Target::parse(&target, TargetLimits::default());
                record.words(&[
                    u64::from(matches!(parsed, Err(TargetError::InvalidSyntax))),
                    u64::from(matches!(parsed, Err(TargetError::InvalidEscape))),
                ]);
            }
        }
    }
    record.verdict("byte_classes/targets_accept_exactly_the_origin_form_bytes");
}
