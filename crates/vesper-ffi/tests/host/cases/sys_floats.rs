// `f32`/`f64` by value in `.vsys` (§16.3, graphics gap 1): float
// parameters and results are floating-point register carriers, part of a
// descriptor's identity, and never variadic.
use vesper_ffi::sys::*;

fn source(triple: &str, abi: &str, body: &str) -> String {
    format!(
        r#"sys library Fixture (
        target = "{triple}", abi = "{abi}",
        link = "dynamic", name = "m",
        artifact = "blake3:{}"
    ) {{ {body} }}"#,
        "0".repeat(64)
    )
}
fn linux(body: &str) -> Result<LibraryDescriptor, Error> {
    parse(
        &source("x86_64-unknown-linux-gnu", "sysv64", body),
        Limits::default(),
    )
}

#[test]
fn floats_are_float_register_carriers() {
    crate::sample::collect("sys_floats/floats_are_float_register_carriers", || {
        let lib = linux(
            "fn ldexp(x: f64, exp: i32) -> ForeignVal[f64];\n\
         fn sqrtf(x: f32) -> ForeignVal[f32];\n\
         callback Curve(x: f64) -> ForeignVal[f64];",
        )
        .unwrap();
        let ldexp = lib.function("ldexp").unwrap();
        crate::sample::pair(
            "parameter",
            &(ldexp.parameters()[0].ty()),
            &(&ParameterType::Value(ValueType::Float(Float::F64))),
        );
        crate::sample::pair(
            "result",
            &(ldexp.result()),
            &(&ValueType::Float(Float::F64)),
        );
        let abi = ldexp.abi();
        crate::sample::pair(
            "registers",
            &(abi.parameters),
            &([AbiType::Float(Float::F64), AbiType::Integer(Scalar::I32)]),
        );
        crate::sample::pair("return", &(abi.result), &(Some(AbiType::Float(Float::F64))));
        crate::sample::pair(
            "single",
            &(lib.function("sqrtf").unwrap().abi().result),
            &(Some(AbiType::Float(Float::F32))),
        );
        crate::sample::pair(
            "curve",
            &(lib.function("Curve").unwrap().abi().parameters),
            &([AbiType::Float(Float::F64)]),
        );
    })
}

#[test]
fn float_widths_are_part_of_the_identity() {
    crate::sample::collect("sys_floats/float_widths_are_part_of_the_identity", || {
        let a = linux("fn f(x: f64) -> ForeignVal[f64];").unwrap();
        let b = linux("fn f(x: f32) -> ForeignVal[f64];").unwrap();
        let c = linux("fn f(x: u64) -> ForeignVal[u64];").unwrap();
        crate::sample::pair("first identity", &(a.identity()), &(b.identity()));
        crate::sample::pair("second identity", &(a.identity()), &(c.identity()));
    })
}

#[test]
fn floats_are_never_variadic() {
    crate::sample::collect("sys_floats/floats_are_never_variadic", || {
        // C promotes a variadic float to double and some targets pass it in a
        // float register, some in an integer one: refused, not guessed.
        let e = linux("fn printf(nocapture in format: CStr, ..., x: f64) -> ForeignVal[i32];")
            .unwrap_err();
        crate::sample::sample("variadic width", &(e.to_string()));
    })
}

#[test]
fn apple_padding_counts_only_integer_registers() {
    crate::sample::collect(
        "sys_floats/apple_padding_counts_only_integer_registers",
        || {
            // `x` takes `v0`, so the fixed words use one integer register (`fd`)
            // and seven zero words fill `x1`-`x7`.
            let lib = parse(
                &source(
                    "aarch64-apple-darwin",
                    "darwin64",
                    "fn f(x: f64, fd: i32, ..., arg: i64) -> ForeignVal[i32];",
                ),
                Limits::default(),
            )
            .unwrap();
            let abi = lib.function("f").unwrap().abi();
            crate::sample::pair(
                "padding",
                &(abi.variadic),
                &(Some(Variadic {
                    first: 9,
                    padding: 7,
                })),
            );
        },
    )
}

#[test]
fn float_names_are_reserved() {
    crate::sample::collect("sys_floats/float_names_are_reserved", || {
        for body in ["affine extern type f64;", "enum f32: u8 { A = 0 }"] {
            crate::sample::sample("reserved", &(linux(body).is_err()));
        }
    })
}

/// The most floating-point arguments RISC-V LP64D passes in `fa0`-`fa7`.
const LP64D_FLOAT_REGISTERS: usize = 8;

fn riscv(body: &str) -> Result<LibraryDescriptor, Error> {
    parse(
        &source("riscv64gc-unknown-linux-gnu", "lp64d", body),
        Limits::default(),
    )
}

fn float_arguments(count: usize) -> String {
    let parameters: Vec<String> = (0..count).map(|i| format!("x{i}: f64")).collect();
    format!("fn many({}) -> ForeignVal[f64];", parameters.join(", "))
}

#[test]
fn riscv_libraries_use_the_lp64d_convention() {
    crate::sample::collect(
        "sys_floats/riscv_libraries_use_the_lp64d_convention",
        || {
            let lib = riscv("fn ldexp(x: f64, exp: i32) -> ForeignVal[f64];").unwrap();
            crate::sample::sample("target", &(lib.target()));
            crate::sample::sample("triple", &(lib.target().triple()));
            crate::sample::sample("convention", &(lib.target().convention()));
            crate::sample::sample(
                "name",
                &(lib.function("ldexp").unwrap().abi().convention.name()),
            );
            // The calling convention must match the target.
            let wrong = parse(
                &source(
                    "riscv64gc-unknown-linux-gnu",
                    "sysv64",
                    "fn f() -> ForeignVal[u64];",
                ),
                Limits::default(),
            )
            .unwrap_err();
            crate::sample::sample("invalid target", &(wrong.kind));
        },
    )
}

#[test]
fn riscv_cfg_attributes_name_the_architecture() {
    crate::sample::collect(
        "sys_floats/riscv_cfg_attributes_name_the_architecture",
        || {
            let lib = riscv(
                "@cfg(os = \"linux\", arch = \"riscv64\") fn here() -> ForeignVal[u64];\n\
         @cfg(arch = \"aarch64\") fn there() -> ForeignVal[u64];",
            )
            .unwrap();
            crate::sample::sample("selected", &(lib.function("here").is_some()));
            crate::sample::sample("excluded", &(lib.function("there").is_none()));
        },
    )
}

#[test]
fn lp64d_refuses_a_ninth_float_argument() {
    crate::sample::collect("sys_floats/lp64d_refuses_a_ninth_float_argument", || {
        crate::sample::sample(
            "limit",
            &(riscv(&float_arguments(LP64D_FLOAT_REGISTERS)).is_ok()),
        );
        let error = riscv(&float_arguments(LP64D_FLOAT_REGISTERS + 1)).unwrap_err();
        crate::sample::sample("ninth", &(error.kind));
        crate::sample::sample("detail", &(error.message));
        // Other targets pass the extra floats on the stack and keep them.
        crate::sample::sample(
            "linux",
            &(linux(&float_arguments(LP64D_FLOAT_REGISTERS + 1)).is_ok()),
        );
    })
}
