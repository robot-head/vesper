// `nocapture in argv: CStrList`: a NULL-terminated `char *const argv[]` built
// from one byte slice.
use vesper_ffi::sys::*;

fn parse_body(body: &str) -> Result<LibraryDescriptor, Error> {
    parse(
        &format!(
            r#"sys library Fixture (
            target = "x86_64-unknown-linux-gnu", abi = "sysv64",
            link = "dynamic", name = "c",
            artifact = "blake3:{}"
        ) {{ {body} }}"#,
            "0".repeat(64)
        ),
        Limits::default(),
    )
}

#[test]
fn a_cstr_list_is_one_pointer() {
    crate::sample::collect("sys_cstr_list/a_cstr_list_is_one_pointer", || {
        let lib = parse_body(
        "fn execv(nocapture in path: CStr, nocapture in argv: CStrList) -> ForeignVal[i32] errno;",
    )
    .unwrap();
        let f = lib.function("execv").unwrap();
        crate::sample::pair(
            "argument",
            &(f.parameters()[1].ty()),
            &(&ParameterType::CStrList),
        );
        crate::sample::pair(
            "ABI",
            &(f.abi().parameters),
            &(vec![AbiType::Pointer, AbiType::Pointer]),
        );
        // Only a `CStr` can refuse a call.
        crate::sample::sample("takes CStr", &(f.takes_cstr()));
        let g = parse_body("fn g(nocapture in argv: CStrList) -> ForeignVal[i32];").unwrap();
        crate::sample::sample("takes list", &(g.function("g").unwrap().takes_cstr()));
    })
}

#[test]
fn a_cstr_list_is_only_read_and_never_null() {
    crate::sample::collect(
        "sys_cstr_list/a_cstr_list_is_only_read_and_never_null",
        || {
            for body in [
                "fn f(nocapture inout argv: CStrList) -> ForeignVal[i32];",
                "fn f(nocapture in argv: Option[CStrList]) -> ForeignVal[i32];",
            ] {
                let e = parse_body(body).unwrap_err();
                crate::sample::sample("restriction", &(e.to_string()));
            }
        },
    )
}

#[test]
fn a_cstr_list_has_its_own_identity() {
    crate::sample::collect("sys_cstr_list/a_cstr_list_has_its_own_identity", || {
        let list = parse_body("fn f(nocapture in argv: CStrList) -> ForeignVal[i32];").unwrap();
        let string = parse_body("fn f(nocapture in argv: CStr) -> ForeignVal[i32];").unwrap();
        crate::sample::pair("descriptor", &(list.identity()), &(string.identity()));
    })
}

#[test]
fn the_cstr_list_name_is_reserved() {
    crate::sample::collect("sys_cstr_list/the_cstr_list_name_is_reserved", || {
        for body in [
            "affine extern type CStrList; fn f() -> ForeignVal[Unit];",
            "enum CStrList: u8 { X = 1 } fn f() -> ForeignVal[Unit];",
            "wire struct CStrList { x: u8 } fn f() -> ForeignVal[Unit];",
        ] {
            let e = parse_body(body).unwrap_err();
            crate::sample::sample("kind", &(e.kind));
            crate::sample::sample("reserved", &(e.to_string()));
        }
    })
}

// `-> ForeignVal[Option[CStr]]`: a C string result.
#[test]
fn a_c_string_result_is_one_pointer() {
    crate::sample::collect("sys_cstr_list/a_c_string_result_is_one_pointer", || {
        let lib =
            parse_body("fn getenv(nocapture in name: CStr) -> ForeignVal[Option[CStr]];").unwrap();
        let f = lib.function("getenv").unwrap();
        crate::sample::pair("result", &(f.result()), &(&ValueType::CStr));
        crate::sample::pair("result ABI", &(f.abi().result), &(Some(AbiType::Pointer)));
        let address = parse_body("fn getenv(nocapture in name: CStr) -> ForeignVal[u64];").unwrap();
        crate::sample::pair("address", &(lib.identity()), &(address.identity()));
    })
}

#[test]
fn a_callback_cannot_return_a_c_string() {
    crate::sample::collect("sys_cstr_list/a_callback_cannot_return_a_c_string", || {
        let e = parse_body(
            "callback Name(x: u64) -> ForeignVal[Option[CStr]]; fn f() -> ForeignVal[Unit];",
        )
        .unwrap_err();
        crate::sample::sample("callback", &(e.to_string()));
    })
}
