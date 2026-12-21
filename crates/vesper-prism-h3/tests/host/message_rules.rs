//! HTTP/3 message validation (RFC 9114 §4.1.2, §4.2, §4.3) through the
//! public API, so both builds and the divergent port builds
//! (`port/check.sh`) run it.

pub mod observations;

use vesper_prism_h3::message::{
    MessageError, RequestHead, check_trailers, parse_request, parse_response,
};
use vesper_prism_h3::qpack::Field;

fn req(list: &[(&str, &str)]) -> Result<RequestHead, MessageError> {
    parse_request(list.iter().map(|(n, v)| Field::new(*n, *v)).collect())
}

#[test]
fn request_rules() {
    crate::observations::collect("message_rules/request_rules", || {
        let ok = req(&[
            (":method", "GET"),
            (":scheme", "https"),
            (":authority", "a.test"),
            (":path", "/x"),
            ("accept", "*/*"),
        ])
        .unwrap();
        crate::observations::sample("ok.authority.as deref", &ok.authority.as_deref());
        crate::observations::sample("ok.fields.len", &ok.fields.len());
        // Host instead of :authority.
        let h = req(&[
            (":method", "GET"),
            (":scheme", "https"),
            (":path", "/"),
            ("host", "b.test"),
        ])
        .unwrap();
        crate::observations::sample("h.authority.as deref", &h.authority.as_deref());
        for (fields, err) in [
            (
                vec![(":method", "GET"), (":path", "/")],
                MessageError::MissingPseudoHeader,
            ),
            (
                vec![(":method", "GET"), (":scheme", "https"), (":path", "/")],
                MessageError::MissingPseudoHeader,
            ),
            (
                vec![(":method", "GET"), (":method", "GET")],
                MessageError::DuplicatePseudoHeader,
            ),
            (
                vec![("accept", "x"), (":method", "GET")],
                MessageError::PseudoAfterRegular,
            ),
            (
                vec![(":protocol", "websocket")],
                MessageError::MissingPseudoHeader,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":protocol", "websocket"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                ],
                MessageError::InvalidPseudoHeader,
            ),
            (
                vec![
                    (":method", "CONNECT"),
                    (":protocol", "webtransport"),
                    (":authority", "a"),
                    (":path", "/"),
                ],
                MessageError::MissingPseudoHeader,
            ),
            (
                vec![(":method", "CONNECT"), (":authority", "a:443")],
                MessageError::UnsupportedConnect,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", ""),
                ],
                MessageError::InvalidPseudoHeader,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("Accept", "x"),
                ],
                MessageError::InvalidFieldName,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("x", " y"),
                ],
                MessageError::InvalidFieldValue,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("connection", "close"),
                ],
                MessageError::ConnectionSpecificField,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("te", "gzip"),
                ],
                MessageError::ConnectionSpecificField,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("host", "b"),
                ],
                MessageError::AuthorityMismatch,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("content-length", "1"),
                    ("content-length", "2"),
                ],
                MessageError::InvalidContentLength,
            ),
            (
                vec![
                    (":method", "GET"),
                    (":scheme", "https"),
                    (":authority", "a"),
                    (":path", "/"),
                    ("content-length", "-1"),
                ],
                MessageError::InvalidContentLength,
            ),
        ] {
            crate::observations::pair("invalid request", &req(&fields), &Err(err));
        }
    })
}

#[test]
fn response_rules() {
    crate::observations::collect("message_rules/response_rules", || {
        let r = parse_response(vec![
            Field::new(":status", "204"),
            Field::new("server", "prism"),
        ])
        .unwrap();
        crate::observations::sample("r.status", &r.status);
        crate::observations::pair(
            "parse response",
            &parse_response(vec![Field::new(":status", "20")]),
            &Err(MessageError::InvalidStatus),
        );
        crate::observations::pair(
            "parse response 2",
            &parse_response(vec![Field::new(":path", "/")]),
            &Err(MessageError::UnknownPseudoHeader),
        );
        crate::observations::pair(
            "check trailers",
            &check_trailers(&[Field::new(":status", "200")]),
            &Err(MessageError::UnknownPseudoHeader),
        );
    })
}

fn base() -> Vec<(&'static str, &'static str)> {
    vec![
        (":method", "POST"),
        (":scheme", "https"),
        (":authority", "a.test"),
        (":path", "/up"),
    ]
}

#[test]
fn content_length_and_host_rules() {
    crate::observations::collect("message_rules/content_length_and_host_rules", || {
        let mut f = base();
        f.extend([
            ("content-length", "12"),
            ("x", "y"),
            ("content-length", "12"),
        ]);
        let r = req(&f).unwrap();
        crate::observations::sample("r.content length", &r.content_length);
        crate::observations::sample("r.method", &r.method);
        crate::observations::sample("r.path", &r.path);
        crate::observations::sample("r.fields.len", &r.fields.len());
        let mut f = base();
        f.push(("content-length", "18446744073709551615"));
        crate::observations::pair("req f", &req(&f), &Err(MessageError::InvalidContentLength));
        let mut f = base();
        f.push(("content-length", "9999999999999999999"));
        crate::observations::sample("req f.content length", &req(&f).unwrap().content_length);
        // Two Host fields disagree with themselves even when they match.
        let f = vec![
            (":method", "GET"),
            (":scheme", "https"),
            (":path", "/"),
            ("host", "a"),
            ("host", "a"),
        ];
        crate::observations::pair("req f 2", &req(&f), &Err(MessageError::AuthorityMismatch));
        // A matching Host is fine; TE: trailers is allowed.
        let mut f = base();
        f.extend([("host", "a.test"), ("te", "trailers")]);
        crate::observations::sample("req f.is ok", &req(&f).is_ok());
        // Extended CONNECT.
        let r = req(&[
            (":method", "CONNECT"),
            (":protocol", "webtransport"),
            (":scheme", "https"),
            (":authority", "a.test"),
            (":path", "/wt"),
        ])
        .unwrap();
        crate::observations::sample("r.protocol.as deref", &r.protocol.as_deref());
    })
}

#[test]
fn pseudo_header_values_are_checked() {
    crate::observations::collect("message_rules/pseudo_header_values_are_checked", || {
        let mut f = base();
        f[3] = (":path", "/a b");
        crate::observations::pair("req f", &req(&f), &Err(MessageError::InvalidPseudoHeader));
        let mut f = base();
        f[0] = (":method", "G(T");
        crate::observations::pair("req f 2", &req(&f), &Err(MessageError::InvalidPseudoHeader));
        // Not UTF-8.
        let mut fields: Vec<Field> = base().iter().map(|(n, v)| Field::new(*n, *v)).collect();
        fields[3] = Field::new(":path", &b"/\xff"[..]);
        crate::observations::pair(
            "parse request fields",
            &parse_request(fields),
            &Err(MessageError::InvalidFieldValue),
        );
        let mut f = base();
        f.push((":status", "200"));
        crate::observations::pair("req f 3", &req(&f), &Err(MessageError::UnknownPseudoHeader));
        let mut f = base();
        f.push(("x", "a\rb"));
        crate::observations::pair("req f 4", &req(&f), &Err(MessageError::InvalidFieldValue));
        let mut f = base();
        f.push(("", "x"));
        crate::observations::pair("req f 5", &req(&f), &Err(MessageError::InvalidFieldName));
        let mut f = base();
        f.push(("x", "a\t"));
        crate::observations::pair("req f 6", &req(&f), &Err(MessageError::InvalidFieldValue));
    })
}

#[test]
fn response_statuses() {
    crate::observations::collect("message_rules/response_statuses", || {
        for (s, ok) in [
            ("100", true),
            ("599", true),
            ("099", false),
            ("600", false),
            ("2x0", false),
        ] {
            let r = parse_response(vec![
                Field::new(":status", s),
                Field::new("content-length", "5"),
            ]);
            crate::observations::pair("accepted status", &r.is_ok(), &ok);
            if let Ok(r) = r {
                crate::observations::pair("status digits", &r.status.to_string(), &s);
                crate::observations::sample("content length", &r.content_length);
                crate::observations::sample("regular fields", &r.fields.len());
            }
        }
        crate::observations::pair(
            "parse response vec",
            &parse_response(vec![]),
            &Err(MessageError::MissingPseudoHeader),
        );
        crate::observations::pair(
            "parse response",
            &parse_response(vec![
                Field::new(":status", "200"),
                Field::new(":status", "200"),
            ]),
            &Err(MessageError::DuplicatePseudoHeader),
        );
        crate::observations::sample(
            "check trailers.is ok",
            &check_trailers(&[Field::new("x-checksum", "abc")]).is_ok(),
        );
        crate::observations::pair(
            "check trailers",
            &check_trailers(&[Field::new("upgrade", "h2c")]),
            &Err(MessageError::ConnectionSpecificField),
        );
    })
}
