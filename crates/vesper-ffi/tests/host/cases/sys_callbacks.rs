// Callback types and `#[link_name]` in `.vsys` (§16.3): `callback Name(..) ->
// ForeignVal[R];` declares a C function pointer type, which is a copyable
// handle and whose call is the library function `Name` taking the pointer
// first; `#[link_name = "sym"]` lets several typed declarations import one C
// symbol, as loaders such as `vkGetInstanceProcAddr` and `dlsym` need.
use vesper_ffi::sys::*;

fn library(link: &str, body: &str) -> Result<LibraryDescriptor, Error> {
    parse(
        &format!(
            r#"sys library Fixture (
            target = "x86_64-unknown-linux-gnu", abi = "sysv64",
            link = "dynamic", name = "{link}",
            artifact = "blake3:{}"
        ) {{ {body} }}"#,
            "0".repeat(64)
        ),
        Limits::default(),
    )
}
fn linux(body: &str) -> Result<LibraryDescriptor, Error> {
    library("c", body)
}

#[test]
fn link_name_and_default_unit_preserve_the_foreign_signature() {
    crate::sample::collect(
        "sys_callbacks/link_name_and_default_unit_preserve_the_foreign_signature",
        || {
            let short = linux(r#"@link_name("_cleanup2") fn close(n: u64);"#).unwrap();
            let explicit =
                linux(r#"#[link_name = "_cleanup2"] fn close(n: u64) -> ForeignVal[Unit];"#)
                    .unwrap();
            crate::sample::pair(
                "name",
                &(short.function("close").unwrap().link_name()),
                &(Some("_cleanup2")),
            );
            crate::sample::pair(
                "canonical",
                &(short.canonical_bytes()),
                &(explicit.canonical_bytes()),
            );
        },
    )
}

#[test]
fn target_conditions_select_declarations_before_name_resolution() {
    crate::sample::collect(
        "sys_callbacks/target_conditions_select_declarations_before_name_resolution",
        || {
            let filtered = linux(
                r#"
        @cfg(os = "windows") const LEN: u32 = 5;
        @cfg(os = "linux") const LEN: u32 = 3;
        @cfg(arch = "aarch64") wire struct Frame { data: ByteArray[ABSENT] }
        @cfg(arch = "x86_64") wire struct Frame { data: ByteArray[LEN] }
        @link_name("linux_flush") @cfg(os = "linux", arch = "x86_64") fn flush();
        @cfg(os = "macos") fn flush() -> ForeignVal[u64];
        "#,
            )
            .unwrap();
            let expected = linux(
                r#"const LEN: u32 = 3;
        wire struct Frame { data: ByteArray[3] }
        @link_name("linux_flush") fn flush();"#,
            )
            .unwrap();
            crate::sample::pair(
                "filtered",
                &(filtered.canonical_bytes()),
                &(expected.canonical_bytes()),
            );
            crate::sample::sample(
                "duplicate",
                &(linux(r#"fn flush(); @cfg(os = "linux") fn flush();"#)
                    .unwrap_err()
                    .kind),
            );
            for body in [
                r#"@cfg(os = "linux", os = "macos") fn flush();"#,
                r#"@cfg(os = "plan9") fn flush();"#,
                r#"@cfg(arch = "riscv64") fn flush();"#,
                r#"@cfg(target = "linux") fn flush();"#,
                "@cfg() fn flush();",
            ] {
                crate::sample::sample("invalid cfg", &(linux(body).is_err()));
            }
        },
    )
}

const LOADER: &str = r#"
    linear extern type Instance;
    fn destroy(sink i: Instance) -> ForeignVal[Unit];
    callback Add(a: u64, b: u64) -> ForeignVal[u64];
    callback Notify(in i: Instance, code: i32) -> ForeignVal[Unit];
    #[link_name = "lookup"]
    fn lookup_add(nocapture in name: CStr) -> ForeignVal[Option[Add]];
    #[link_name = "lookup"]
    fn lookup_notify(nocapture in name: CStr) -> ForeignVal[NonNull[Notify]];
"#;

#[test]
fn a_callback_type_is_a_copyable_handle_with_a_call() {
    crate::sample::collect(
        "sys_callbacks/a_callback_type_is_a_copyable_handle_with_a_call",
        || {
            let lib = linux(LOADER).unwrap();
            let add = lib.extern_type("Add").unwrap();
            crate::sample::sample("linearity", &(add.linearity()));
            crate::sample::sample("drop import", &(add.drop_import()));
            let call = lib.function("Add").unwrap();
            crate::sample::sample("indirect", &(call.is_indirect()));
            crate::sample::sample("arity", &(call.parameters().len()));
            crate::sample::pair("callee", &(call.parameters()[0].name()), &(CALLEE));
            crate::sample::sample(
                "Add",
                &(matches!(
                    call.parameters()[0].ty(),
                    ParameterType::Handle { handle, access: HandleAccess::In } if handle.name() == "Add"
                )),
            );
            // The pointer is the callee, not an argument word.
            let abi = call.abi();
            crate::sample::pair(
                "registers",
                &(abi.parameters),
                &(vec![AbiType::Integer(Scalar::U64), AbiType::Integer(Scalar::U64)]),
            );
            crate::sample::pair(
                "return",
                &(abi.result),
                &(Some(AbiType::Integer(Scalar::U64))),
            );
            let notify = lib.function("Notify").unwrap();
            crate::sample::sample(
                "Instance",
                &(matches!(
                    notify.parameters()[1].ty(),
                    ParameterType::Handle { handle, access: HandleAccess::In } if handle.name() == "Instance"
                )),
            );
        },
    )
}

#[test]
fn link_names_let_typed_declarations_share_a_symbol() {
    crate::sample::collect(
        "sys_callbacks/link_names_let_typed_declarations_share_a_symbol",
        || {
            let lib = linux(LOADER).unwrap();
            let a = lib.function("lookup_add").unwrap();
            let n = lib.function("lookup_notify").unwrap();
            crate::sample::sample("first symbol", &(a.link_symbol()));
            crate::sample::sample("second symbol", &(n.link_symbol()));
            crate::sample::pair("link name", &(a.link_name()), &(Some("lookup")));
            crate::sample::sample("indirect", &(a.is_indirect()));
            crate::sample::sample(
                "nullable",
                &(matches!(
                    a.result(),
                    ValueType::Handle { handle, nullable: true } if handle.name() == "Add"
                )),
            );
            crate::sample::sample(
                "nonnull",
                &(matches!(
                    n.result(),
                    ValueType::NonNullHandle { handle } if handle.name() == "Notify"
                )),
            );
            crate::sample::sample(
                "default symbol",
                &(lib.function("destroy").unwrap().link_symbol()),
            );
            crate::sample::sample(
                "default name",
                &(lib.function("destroy").unwrap().link_name()),
            );
        },
    )
}

#[test]
fn callbacks_and_link_names_have_their_own_identity() {
    crate::sample::collect(
        "sys_callbacks/callbacks_and_link_names_have_their_own_identity",
        || {
            let plain = linux("fn lookup(nocapture in name: CStr) -> ForeignVal[u64];").unwrap();
            let renamed = linux(
                r#"#[link_name = "lookup"] fn find(nocapture in name: CStr) -> ForeignVal[u64];"#,
            )
            .unwrap();
            let with_callback = linux(
        "fn lookup(nocapture in name: CStr) -> ForeignVal[u64]; callback Tick() -> ForeignVal[u64];",
    )
    .unwrap();
            crate::sample::pair("renamed", &(plain.identity()), &(renamed.identity()));
            crate::sample::pair("callback", &(plain.identity()), &(with_callback.identity()));
            // The declarations are spelled in the canonical text.
            let text = String::from_utf8_lossy(with_callback.canonical_bytes()).into_owned();
            crate::sample::sample("callbacks", &(text));
            crate::sample::sample("extern types", &(text));
            let text = String::from_utf8_lossy(renamed.canonical_bytes()).into_owned();
            crate::sample::sample("names", &(text));
            // A library with neither keeps its bytes.
            let text = String::from_utf8_lossy(plain.canonical_bytes()).into_owned();
            crate::sample::sample("plain", &text);
            crate::sample::sample("plain callbacks", &text);
        },
    )
}

#[test]
fn callback_parameters_are_words() {
    crate::sample::collect("sys_callbacks/callback_parameters_are_words", || {
        let e =
            linux("callback Sum(nocapture in xs: CSlice[u64]) -> ForeignVal[u64];").unwrap_err();
        crate::sample::sample("words", &(e.to_string()));
        // Pointers, C strings, handles and other callbacks are words.
        linux(
            "linear extern type H; fn close(sink h: H) -> ForeignVal[Unit];
         callback Hook(nocapture in s: CStr, nocapture inout n: u64, in h: H) -> ForeignVal[i32];
         callback Outer(in inner: Hook) -> ForeignVal[Unit];
         fn install(in hook: Outer) -> ForeignVal[i32];",
        )
        .unwrap();
    })
}

#[test]
fn malformed_callbacks_and_link_names_are_refused() {
    crate::sample::collect(
        "sys_callbacks/malformed_callbacks_and_link_names_are_refused",
        || {
            for body in [
                // Not variadic.
                "callback F(a: i32, ..., b: i64) -> ForeignVal[i32]; fn g() -> ForeignVal[u64];",
                // A function pointer is lent `in` only.
                "callback F() -> ForeignVal[u64]; fn g(sink f: F) -> ForeignVal[Unit];",
                "callback F() -> ForeignVal[u64]; fn g(inout f: F) -> ForeignVal[Unit];",
                // A mode is still required, as for every handle.
                "callback F() -> ForeignVal[u64]; fn g(f: F) -> ForeignVal[Unit];",
                // Names are unique across functions and types.
                "callback g() -> ForeignVal[u64]; fn g() -> ForeignVal[u64];",
                "linear extern type F; fn close(sink f: F) -> ForeignVal[Unit]; callback F() -> ForeignVal[u64];",
                "callback u64() -> ForeignVal[u64];",
                "callback F(callee: u64) -> ForeignVal[u64];",
                // link_name names a C identifier and precedes a `fn`.
                r#"#[link_name = "a-b"] fn g() -> ForeignVal[u64];"#,
                r#"#[link_name = "lookup"] callback F() -> ForeignVal[u64];"#,
                r#"#[link = "lookup"] fn g() -> ForeignVal[u64];"#,
                r#"@link_name("a-b") fn g();"#,
                r#"@link_name("") fn g();"#,
                r#"@link_name("7lookup") fn g();"#,
                r#"@link_name("lookup") callback F() -> ForeignVal[u64];"#,
                r#"@link_name("a") @link_name("b") fn g();"#,
                "callback F(); fn g();",
                "fn g() -> Unit;",
            ] {
                crate::sample::sample("invalid", &(linux(body).is_err()));
            }
        },
    )
}

#[test]
fn manifest_escapes_are_decoded_before_ascii_and_symbol_checks() {
    crate::sample::collect(
        "sys_callbacks/manifest_escapes_are_decoded_before_ascii_and_symbol_checks",
        || {
            let short = linux(r#"@link_name("\x5fcl\u{65}anup") fn close();"#).unwrap();
            let explicit = linux(r#"@link_name("_cleanup") fn close();"#).unwrap();
            crate::sample::pair(
                "canonical",
                &(short.canonical_bytes()),
                &(explicit.canonical_bytes()),
            );
            for symbol in [
                r"bad\0",
                r"bad\n",
                r"bad\xE9",
                r"bad\u{D800}",
                r"bad\u{110000}",
            ] {
                let error = linux(&format!(r#"@link_name("{symbol}") fn close();"#)).unwrap_err();
                crate::sample::sample("escape", &(error.kind));
            }
        },
    )
}

#[test]
fn versioned_link_names_are_bare_names() {
    crate::sample::collect("sys_callbacks/versioned_link_names_are_bare_names", || {
        let body = "fn g_free(x: u64) -> ForeignVal[Unit];";
        crate::sample::sample(
            "version",
            &(library("glib-2.0", body).unwrap().link().name()),
        );
        for bad in ["../glib", "glib..2", ".glib", "a/b", "-lglib"] {
            crate::sample::sample("invalid", &(library(bad, body).is_err()));
        }
    })
}

#[test]
fn functions_are_handed_to_c_nocapture_or_retained() {
    crate::sample::collect(
        "sys_callbacks/functions_are_handed_to_c_nocapture_or_retained",
        || {
            let lib = linux(
                "callback Step(acc: u64, i: u64) -> ForeignVal[u64];
         callback Handler(sig: i32) -> ForeignVal[Unit];
         fn fold(nocapture f: Step, n: u64) -> ForeignVal[u64];
         fn signal(sig: i32, retain h: Handler) -> ForeignVal[u64];
         fn fcntl(fd: i32, cmd: i32, ..., nocapture f: Step) -> ForeignVal[i32];",
            )
            .unwrap();
            let fold = lib.function("fold").unwrap();
            crate::sample::sample(
                "step",
                &(matches!(
                    fold.parameters()[0].ty(),
                    ParameterType::Function { callback, retain: false } if callback.name() == "Step"
                )),
            );
            crate::sample::sample("ABI", &(fold.abi().parameters[0]));
            let signal = lib.function("signal").unwrap();
            crate::sample::sample(
                "retained",
                &(matches!(
                    signal.parameters()[1].ty(),
                    ParameterType::Function { callback, retain: true } if callback.name() == "Handler"
                )),
            );
            // A function pointer is one word, so it may be a variadic argument.
            crate::sample::sample(
                "fcntl",
                &(lib.function("fcntl").unwrap().abi().parameters.len()),
            );
            let text = String::from_utf8_lossy(lib.canonical_bytes()).into_owned();
            crate::sample::sample("manifest", &(text));
            for body in [
                // The type must be a callback type.
                "fn f(nocapture g: u64) -> ForeignVal[u64];",
                "linear extern type H; fn close(sink h: H) -> ForeignVal[Unit]; fn f(retain g: H) -> ForeignVal[u64];",
                // A callback does not take a function itself.
                "callback A() -> ForeignVal[u64]; callback B(nocapture a: A) -> ForeignVal[u64]; fn f() -> ForeignVal[u64];",
            ] {
                crate::sample::sample("invalid", &(linux(body).is_err()));
            }
        },
    )
}
