//! Rebuilds a [`LibraryDescriptor`] from its canonical bytes.
//!
//! The canonical encoding (`canonicalize` in the parent module) spells every
//! declaration a descriptor holds, so a library parsed elsewhere (the Vesper
//! `@vesper/vsys` parser) crosses back into this crate as those bytes. This
//! decoder is the inverse of `canonicalize`: it reads the same fields in the
//! same order, resolves names to the enums, extern types and wire structs
//! declared later in the stream, and derives what the bytes leave out (the
//! calling convention, wire struct layouts, the identity digest).
use super::{
    Access, CallingConvention, ConstDescriptor, EnumDescriptor, Error, ErrorKind,
    ExternTypeDescriptor, Float, FunctionDescriptor, HandleAccess, LibraryDescriptor, Linearity,
    LinkDescriptor, LinkMode, ParameterDescriptor, ParameterType, Pointee, PointerAccess, SCHEMA,
    Scalar, Target, ValueType, WireStructData, WireStructDescriptor,
};
use crate::{Declaration, Endian, Field, Integer, Registry, WireType};
use std::sync::Arc;

/// Tags of the sections that follow the direct functions, in stream order.
const SECTION_CALLBACKS: &str = "callbacks";
const SECTION_WIRE_STRUCTS: &str = "wire-structs";
const SECTION_EXTERN_TYPES: &str = "extern-types";
const SECTION_DROP_IMPORTS: &str = "drop-imports";
const SECTION_MAPPINGS: &str = "mappings";
const SECTION_CONSTS: &str = "consts";
/// Tags that may follow a function's result, in the order they are written.
const SUFFIX_MAPPING_LENGTH: &str = "mapping/length-from";
const SUFFIX_ERRNO: &str = "errno/after-call";
const SUFFIX_VARIADIC: &str = "variadic/from";
const SUFFIX_LINK_NAME: &str = "link-name";
/// The data model every descriptor declares.
const DATA_MODEL: &str = "pointer64-little-endian";
/// Tags of an optional text and of the two library link modes.
const OPTION_SOME: &str = "some";
const LINK_STATIC: &str = "static";
const LINK_DYNAMIC: &str = "dynamic";
/// Bytes of a canonical `u16`, `u64` and `i128`-as-`u64` field.
const U16_BYTES: usize = 2;
const U64_BYTES: usize = 8;

fn malformed(why: &str) -> Error {
    Error::new(
        ErrorKind::Syntax,
        0..0,
        format!("malformed canonical descriptor: {why}"),
    )
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn field(&mut self) -> Result<&'a [u8], Error> {
        let head = self
            .bytes
            .get(self.at..self.at + super::CANONICAL_LENGTH_BYTES)
            .ok_or_else(|| malformed("truncated length"))?;
        let length = u32::from_le_bytes(head.try_into().expect("four bytes")) as usize;
        let start = self.at + super::CANONICAL_LENGTH_BYTES;
        let body = self
            .bytes
            .get(start..start + length)
            .ok_or_else(|| malformed("truncated field"))?;
        self.at = start + length;
        Ok(body)
    }
    fn text(&mut self) -> Result<&'a str, Error> {
        std::str::from_utf8(self.field()?).map_err(|_| malformed("text is not UTF-8"))
    }
    fn owned(&mut self) -> Result<String, Error> {
        self.text().map(str::to_owned)
    }
    fn word(&mut self) -> Result<u64, Error> {
        let bytes = self.field()?;
        let array: [u8; U64_BYTES] = bytes.try_into().map_err(|_| malformed("bad count"))?;
        Ok(u64::from_le_bytes(array))
    }
    fn count(&mut self) -> Result<usize, Error> {
        usize::try_from(self.word()?).map_err(|_| malformed("count too large"))
    }
    /// The next text, left unread.
    fn peek(&self) -> Option<&'a str> {
        let mut ahead = Reader {
            bytes: self.bytes,
            at: self.at,
        };
        ahead.text().ok()
    }
    /// Consumes the next text when it is `tag`.
    fn eat(&mut self, tag: &str) -> Result<bool, Error> {
        if self.peek() == Some(tag) {
            self.text()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }
    fn optional(&mut self) -> Result<Option<String>, Error> {
        if self.text()? == OPTION_SOME {
            self.owned().map(Some)
        } else {
            Ok(None)
        }
    }
}

fn scalar(name: &str) -> Result<Scalar, Error> {
    super::parser::scalar(name).ok_or_else(|| malformed("unknown scalar"))
}

#[derive(Debug)]
enum RawValue {
    Unit,
    Scalar(Scalar),
    Float(Float),
    Bool,
    Enum(String),
    Address { pointee: Scalar, nullable: bool },
    Handle { name: String, nullable: bool },
    NonNullHandle(String),
    CStr,
    CWStr,
}

#[derive(Debug)]
enum RawPointee {
    Scalar(Scalar),
    Struct(String),
}

#[derive(Debug)]
enum RawParameter {
    Value(RawValue),
    Slice {
        element: RawPointee,
        access: Access,
        nullable: bool,
    },
    Pointer {
        pointee: RawPointee,
        access: PointerAccess,
        nullable: bool,
    },
    Handle {
        name: String,
        access: HandleAccess,
    },
    CStr,
    CWStr,
    CStrList,
    Function {
        callback: String,
        retain: bool,
    },
    Pinned {
        element: Scalar,
        access: Access,
    },
}

struct RawFunction {
    symbol: String,
    parameters: Vec<(String, RawParameter)>,
    result: RawValue,
    mapping_length: Option<usize>,
    errno: bool,
    variadic: Option<usize>,
    link_name: Option<String>,
    indirect: bool,
}

fn access(r: &mut Reader) -> Result<Access, Error> {
    match r.text()? {
        "in" => Ok(Access::In),
        "inout" => Ok(Access::Inout),
        _ => Err(malformed("unknown access")),
    }
}

fn nullable(r: &mut Reader) -> Result<bool, Error> {
    match r.text()? {
        super::CANONICAL_OPTION => Ok(true),
        super::CANONICAL_NONNULL => Ok(false),
        _ => Err(malformed("unknown nullability")),
    }
}

fn pointee(r: &mut Reader) -> Result<RawPointee, Error> {
    match r.text()? {
        super::CANONICAL_SCALAR => Ok(RawPointee::Scalar(scalar(r.text()?)?)),
        super::CANONICAL_WIRE_STRUCT => Ok(RawPointee::Struct(r.owned()?)),
        _ => Err(malformed("unknown pointee")),
    }
}

fn value(r: &mut Reader) -> Result<RawValue, Error> {
    Ok(match r.text()? {
        "unit" => RawValue::Unit,
        super::CANONICAL_SCALAR => RawValue::Scalar(scalar(r.text()?)?),
        "float" => RawValue::Float(
            super::parser::float(r.text()?).ok_or_else(|| malformed("unknown float"))?,
        ),
        "bool-u8" => RawValue::Bool,
        "enum" => RawValue::Enum(r.owned()?),
        tag @ ("address" | "nullable-address") => RawValue::Address {
            nullable: tag == "nullable-address",
            pointee: scalar(r.text()?)?,
        },
        tag @ ("handle" | "nullable-handle") => RawValue::Handle {
            nullable: tag == "nullable-handle",
            name: r.owned()?,
        },
        "nonnull-handle" => RawValue::NonNullHandle(r.owned()?),
        "nullable-cstr-copy" => RawValue::CStr,
        "nullable-cwstr-copy" => RawValue::CWStr,
        _ => return Err(malformed("unknown value type")),
    })
}

fn parameter(r: &mut Reader) -> Result<RawParameter, Error> {
    Ok(match r.text()? {
        "value" => RawParameter::Value(value(r)?),
        "nocapture-slice" => RawParameter::Slice {
            access: access(r)?,
            element: RawPointee::Scalar(scalar(r.text()?)?),
            nullable: false,
        },
        "nocapture-slice/2" => {
            let access = access(r)?;
            let nullable = nullable(r)?;
            RawParameter::Slice {
                element: pointee(r)?,
                access,
                nullable,
            }
        }
        "nocapture-pointer" => {
            let access = match r.text()? {
                "in" => PointerAccess::In,
                "out" => PointerAccess::Out,
                "inout" => PointerAccess::Inout,
                _ => return Err(malformed("unknown pointer access")),
            };
            let nullable = nullable(r)?;
            RawParameter::Pointer {
                pointee: pointee(r)?,
                access,
                nullable,
            }
        }
        "extern-handle" => {
            let access = match r.text()? {
                "in" => HandleAccess::In,
                "inout" => HandleAccess::Inout,
                "sink" => HandleAccess::Sink,
                _ => return Err(malformed("unknown handle access")),
            };
            RawParameter::Handle {
                access,
                name: r.owned()?,
            }
        }
        "nocapture-cstr" => RawParameter::CStr,
        "nocapture-cwstr" => RawParameter::CWStr,
        "nocapture-cstr-list" => RawParameter::CStrList,
        "callback-function" => {
            let retain = r.text()? == "retain";
            RawParameter::Function {
                retain,
                callback: r.owned()?,
            }
        }
        "pinned-buffer" => {
            let access = access(r)?;
            RawParameter::Pinned {
                access,
                element: scalar(r.text()?)?,
            }
        }
        _ => return Err(malformed("unknown parameter type")),
    })
}

fn function(r: &mut Reader, indirect: bool) -> Result<RawFunction, Error> {
    let symbol = r.owned()?;
    let mut parameters = vec![];
    for _ in 0..r.count()? {
        let name = r.owned()?;
        parameters.push((name, parameter(r)?));
    }
    let result = value(r)?;
    let mapping_length = if r.eat(SUFFIX_MAPPING_LENGTH)? {
        Some(r.count()?)
    } else {
        None
    };
    let errno = r.eat(SUFFIX_ERRNO)?;
    let variadic = if r.eat(SUFFIX_VARIADIC)? {
        Some(r.count()?)
    } else {
        None
    };
    let link_name = if r.eat(SUFFIX_LINK_NAME)? {
        Some(r.owned()?)
    } else {
        None
    };
    Ok(RawFunction {
        symbol,
        parameters,
        result,
        mapping_length,
        errno,
        variadic,
        link_name,
        indirect,
    })
}

fn wire_type(r: &mut Reader) -> Result<WireType, Error> {
    Ok(match r.text()? {
        "integer" => {
            let signed = r.text()? == "i";
            let bytes: [u8; U16_BYTES] = r
                .field()?
                .try_into()
                .map_err(|_| malformed("bad integer width"))?;
            let endian = match r.text()? {
                "native" => Endian::Native,
                "le" => Endian::Little,
                "be" => Endian::Big,
                _ => return Err(malformed("unknown endianness")),
            };
            WireType::Integer(Integer {
                bits: u16::from_le_bytes(bytes),
                signed,
                endian,
            })
        }
        "bytes" => WireType::ByteArray(r.count()?),
        "zero-pad" => WireType::ZeroPad(r.count()?),
        "struct" => WireType::Struct(r.owned()?),
        _ => return Err(malformed("unknown wire field type")),
    })
}

/// The descriptors a resolved name may refer to.
struct Names<'a> {
    enums: &'a [EnumDescriptor],
    externs: &'a [ExternTypeDescriptor],
    structs: &'a [WireStructDescriptor],
}

impl Names<'_> {
    fn enumeration(&self, name: &str) -> Result<EnumDescriptor, Error> {
        self.enums
            .iter()
            .find(|e| e.name() == name)
            .cloned()
            .ok_or_else(|| malformed("unknown enum"))
    }
    fn extern_type(&self, name: &str) -> Result<ExternTypeDescriptor, Error> {
        self.externs
            .iter()
            .find(|t| t.name() == name)
            .cloned()
            .ok_or_else(|| malformed("unknown extern type"))
    }
    fn pointee(&self, raw: RawPointee) -> Result<Pointee, Error> {
        Ok(match raw {
            RawPointee::Scalar(s) => Pointee::Scalar(s),
            RawPointee::Struct(name) => Pointee::Struct(
                self.structs
                    .iter()
                    .find(|w| w.name() == name)
                    .cloned()
                    .ok_or_else(|| malformed("unknown wire struct"))?,
            ),
        })
    }
    fn value(&self, raw: RawValue) -> Result<ValueType, Error> {
        Ok(match raw {
            RawValue::Unit => ValueType::Unit,
            RawValue::Scalar(s) => ValueType::Scalar(s),
            RawValue::Float(f) => ValueType::Float(f),
            RawValue::Bool => ValueType::Bool,
            RawValue::Enum(name) => ValueType::Enum(self.enumeration(&name)?),
            RawValue::Address { pointee, nullable } => ValueType::Address { pointee, nullable },
            RawValue::Handle { name, nullable } => ValueType::Handle {
                handle: self.extern_type(&name)?,
                nullable,
            },
            RawValue::NonNullHandle(name) => ValueType::NonNullHandle {
                handle: self.extern_type(&name)?,
            },
            RawValue::CStr => ValueType::CStr,
            RawValue::CWStr => ValueType::CWStr,
        })
    }
    fn parameter(&self, raw: RawParameter) -> Result<ParameterType, Error> {
        Ok(match raw {
            RawParameter::Value(v) => ParameterType::Value(self.value(v)?),
            RawParameter::Slice {
                element,
                access,
                nullable,
            } => ParameterType::Slice {
                element: self.pointee(element)?,
                access,
                nullable,
            },
            RawParameter::Pointer {
                pointee,
                access,
                nullable,
            } => ParameterType::Pointer {
                pointee: self.pointee(pointee)?,
                access,
                nullable,
            },
            RawParameter::Handle { name, access } => ParameterType::Handle {
                handle: self.extern_type(&name)?,
                access,
            },
            RawParameter::CStr => ParameterType::CStr,
            RawParameter::CWStr => ParameterType::CWStr,
            RawParameter::CStrList => ParameterType::CStrList,
            RawParameter::Function { callback, retain } => ParameterType::Function {
                callback: self.extern_type(&callback)?,
                retain,
            },
            RawParameter::Pinned { element, access } => ParameterType::Pinned { element, access },
        })
    }
}

/// Reads one library from the bytes `canonicalize` wrote.
pub(super) fn library(bytes: &[u8]) -> Result<LibraryDescriptor, Error> {
    let mut r = Reader { bytes, at: 0 };
    if r.text()? != SCHEMA {
        return Err(malformed("unknown schema"));
    }
    let name = r.owned()?;
    let target = match r.text()? {
        super::TRIPLE_LINUX_X86_64 => Target::LinuxX86_64,
        super::TRIPLE_LINUX_AARCH64 => Target::LinuxAarch64,
        super::TRIPLE_DARWIN_AARCH64 => Target::DarwinAarch64,
        super::TRIPLE_WINDOWS_X86_64 => Target::WindowsX86_64,
        super::TRIPLE_LINUX_RISCV64 => Target::LinuxRiscv64,
        _ => return Err(malformed("unknown target")),
    };
    let convention: CallingConvention = target.convention();
    if r.text()? != convention.name() || r.text()? != DATA_MODEL {
        return Err(malformed("target model mismatch"));
    }
    let mode = match r.text()? {
        LINK_STATIC => LinkMode::Static,
        LINK_DYNAMIC => LinkMode::Dynamic,
        _ => return Err(malformed("unknown link mode")),
    };
    let link_name = r.owned()?;
    let artifact_blake3 = r
        .field()?
        .try_into()
        .map_err(|_| malformed("bad artifact digest"))?;
    let header = r.optional()?;
    let pkg_config = r.optional()?;
    let link = LinkDescriptor {
        mode,
        name: link_name,
        artifact_blake3,
        header,
        pkg_config,
    };
    let mut enums = vec![];
    for _ in 0..r.count()? {
        let name = r.owned()?;
        let scalar = scalar(r.text()?)?;
        let mut variants = vec![];
        for _ in 0..r.count()? {
            let variant = r.owned()?;
            variants.push((variant, r.word()?));
        }
        enums.push(EnumDescriptor::new(name, scalar, variants));
    }
    let mut raw_functions = vec![];
    for _ in 0..r.count()? {
        raw_functions.push(function(&mut r, false)?);
    }
    if r.eat(SECTION_CALLBACKS)? {
        for _ in 0..r.count()? {
            raw_functions.push(function(&mut r, true)?);
        }
    }
    let mut declarations = vec![];
    if r.eat(SECTION_WIRE_STRUCTS)? {
        for _ in 0..r.count()? {
            let name = r.owned()?;
            // The size and alignment are recomputed by the layout compiler.
            r.word()?;
            r.word()?;
            let mut fields = vec![];
            for _ in 0..r.count()? {
                let field = r.owned()?;
                fields.push(Field::new(field, wire_type(&mut r)?));
            }
            declarations.push(Declaration::new(name, fields));
        }
    }
    let registry = Registry::new(declarations.iter().cloned())
        .map_err(|e| Error::new(ErrorKind::Duplicate, 0..0, e.to_string()))?;
    let mut wire_structs = vec![];
    for declaration in declarations {
        let layout = registry
            .compile(&declaration.name)
            .map_err(|e| Error::new(ErrorKind::Type, 0..0, e.to_string()))?;
        wire_structs.push(WireStructDescriptor {
            shared: Arc::new(WireStructData {
                declaration,
                layout,
            }),
        });
    }
    // Plain extern types come as written; each callback type is spelled by its
    // call, so its extern type is made from the callback's name.
    let mut plain: Vec<(String, Linearity)> = vec![];
    if r.eat(SECTION_EXTERN_TYPES)? {
        for _ in 0..r.count()? {
            let name = r.owned()?;
            let linearity = match r.text()? {
                "affine" => Linearity::Affine,
                "linear" => Linearity::Linear,
                _ => return Err(malformed("unknown linearity")),
            };
            plain.push((name, linearity));
        }
    }
    let mut drops: Vec<Option<String>> = vec![None; plain.len()];
    if r.eat(SECTION_DROP_IMPORTS)? {
        for slot in &mut drops {
            let symbol = r.owned()?;
            *slot = (!symbol.is_empty()).then_some(symbol);
        }
    }
    let mut extern_types: Vec<ExternTypeDescriptor> = plain
        .into_iter()
        .zip(drops)
        .map(|((name, linearity), drop)| ExternTypeDescriptor {
            name,
            linearity,
            drop,
            mapping: None,
        })
        .collect();
    for f in raw_functions.iter().filter(|f| f.indirect) {
        extern_types.push(ExternTypeDescriptor {
            name: f.symbol.clone(),
            linearity: Linearity::Callback,
            drop: None,
            mapping: None,
        });
    }
    extern_types.sort_by(|a, b| a.name.cmp(&b.name));
    if r.eat(SECTION_MAPPINGS)? {
        for t in &mut extern_types {
            let element = r.text()?;
            t.mapping = if element.is_empty() {
                None
            } else {
                Some(scalar(element)?)
            };
        }
    }
    let mut consts = vec![];
    if r.eat(SECTION_CONSTS)? {
        for _ in 0..r.count()? {
            let name = r.owned()?;
            let scalar = scalar(r.text()?)?;
            let value = r
                .text()?
                .parse::<i128>()
                .map_err(|_| malformed("bad constant"))?;
            consts.push(ConstDescriptor {
                name,
                scalar,
                value,
            });
        }
    }
    if r.at != bytes.len() {
        return Err(malformed("trailing bytes"));
    }
    let names = Names {
        enums: &enums,
        externs: &extern_types,
        structs: &wire_structs,
    };
    let mut functions = vec![];
    for f in raw_functions {
        let mut parameters = vec![];
        for (name, ty) in f.parameters {
            parameters.push(ParameterDescriptor {
                name,
                ty: names.parameter(ty)?,
            });
        }
        functions.push(FunctionDescriptor {
            symbol: f.symbol,
            parameters,
            result: names.value(f.result)?,
            convention,
            errno: f.errno,
            variadic: f.variadic,
            link_name: f.link_name,
            indirect: f.indirect,
            mapping_length: f.mapping_length,
        });
    }
    functions.sort_by(|a, b| a.symbol.cmp(&b.symbol));
    let identity = super::DescriptorId(crate::blake3_digest(bytes));
    Ok(LibraryDescriptor {
        name,
        target,
        link,
        enums,
        wire_structs,
        extern_types,
        functions,
        consts,
        canonical: bytes.to_vec(),
        identity,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sys::{Limits, parse};
    use std::path::{Path, PathBuf};

    const MIN_LIBRARIES_FOUND: usize = 100;
    const TARGETS: [Target; 5] = [
        Target::LinuxX86_64,
        Target::LinuxAarch64,
        Target::DarwinAarch64,
        Target::WindowsX86_64,
        Target::LinuxRiscv64,
    ];

    fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name();
            if path.is_dir() {
                if name != "target" && name != ".git" && name != "node_modules" {
                    sources(&path, found);
                }
            } else if path.extension().is_some_and(|e| e == "vsys") {
                found.push(path);
            }
        }
    }

    /// Every `.vsys` library in the repository decodes back to exactly the
    /// descriptor the Rust parser built from it.
    #[test]
    fn canonical_bytes_decode_to_the_parsed_descriptor() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut found = vec![];
        sources(&root, &mut found);
        assert!(
            found.len() > MIN_LIBRARIES_FOUND,
            "found {} libraries",
            found.len()
        );
        let (mut decoded, mut differences) = (0u64, 0u64);
        for path in found {
            let source = std::fs::read_to_string(&path).unwrap();
            // Package templates leave the target open: try each target.
            for target in TARGETS {
                let text = source
                    .replace("@TARGET@", target.triple())
                    .replace("@ABI@", target.convention().name());
                let Ok(reference) = parse(&text, Limits::default()) else {
                    continue;
                };
                decoded += 1;
                match library(reference.canonical_bytes()) {
                    Ok(ours) if ours == reference => {}
                    Ok(_) => {
                        differences += 1;
                        eprintln!("{}: decoded descriptor differs", path.display());
                    }
                    Err(error) => {
                        differences += 1;
                        eprintln!("{}: {error}", path.display());
                    }
                }
            }
        }
        println!("decode differential differences={differences} cases={decoded}");
        assert_eq!(differences, 0);
        assert!(decoded > MIN_LIBRARIES_FOUND as u64);
    }
}

/// The Vesper parser (`@vesper/vsys`) against the Rust parser: the same
/// libraries accepted and each decoding to the same descriptor.
#[cfg(all(test, vesper_port))]
mod port_differential {
    use super::*;
    use crate::port;
    use crate::sys::{Limits, parse};
    use std::path::{Path, PathBuf};

    const TARGETS: [Target; 5] = [
        Target::LinuxX86_64,
        Target::LinuxAarch64,
        Target::DarwinAarch64,
        Target::WindowsX86_64,
        Target::LinuxRiscv64,
    ];

    fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name();
            if path.is_dir() {
                if name != "target" && name != ".git" && name != "node_modules" {
                    sources(&path, found);
                }
            } else if path.extension().is_some_and(|e| e == "vsys") {
                found.push(path);
            }
        }
    }

    const LCG_MULTIPLIER: u64 = 6364136223846793005;
    const LCG_INCREMENT: u64 = 1442695040888963407;
    const LCG_SHIFT: u32 = 33;
    const SEED: u64 = 0x5eed;
    /// Damaged libraries tried on top of the repository's own.
    const MUTATION_ROUNDS: u32 = 4000;
    /// Kinds of damage `mutate` applies.
    const DAMAGE_KINDS: usize = 4;
    const MIN_LIBRARIES: usize = 100;
    /// Tokens spliced into a library to break it.
    const JUNK: [&str; 10] = [";", ",", "(", ")", "{", "}", "[", "]", "in ", "ForeignVal"];

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(LCG_MULTIPLIER)
                .wrapping_add(LCG_INCREMENT);
            self.0 >> LCG_SHIFT
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    /// Compares both parsers on one source; returns whether it was accepted.
    fn compare(text: &str, differences: &mut u64, report: &str) -> bool {
        let reference = parse(text, Limits::default());
        let ours = port::parse_canonical(text);
        match (reference, ours) {
            (Ok(reference), Ok(bytes)) => {
                match library(&bytes) {
                    Ok(decoded) if decoded == reference => {}
                    other => {
                        *differences += 1;
                        eprintln!("{report}: decoded differently: {:?}", other.err());
                    }
                }
                true
            }
            // Both refuse. The error texts and kinds are the next slice: the
            // Vesper parser reports a site code the Rust kinds and messages
            // are not yet derived from.
            (Err(_), Err(_)) => false,
            (Ok(_), Err(refusal)) => {
                *differences += 1;
                eprintln!("{report}: vesper refuses a valid library: {refusal:?}");
                false
            }
            (Err(reference), Ok(_)) => {
                *differences += 1;
                eprintln!("{report}: vesper accepts: {}", reference.message);
                false
            }
        }
    }

    #[test]
    fn the_vesper_parser_matches_the_rust_parser() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut found = vec![];
        sources(&root, &mut found);
        let mut originals = vec![];
        for path in &found {
            let source = std::fs::read_to_string(path).unwrap();
            for target in TARGETS {
                originals.push((
                    path.display().to_string(),
                    source
                        .replace("@TARGET@", target.triple())
                        .replace("@ABI@", target.convention().name()),
                ));
            }
        }
        let (mut cases, mut accepted, mut differences) = (0u64, 0u64, 0u64);
        for (name, text) in &originals {
            cases += 1;
            accepted += u64::from(compare(text, &mut differences, name));
        }
        // Damaged libraries: truncations, deleted and doubled bytes.
        let mut rng = Rng(SEED);
        let valid: Vec<&String> = originals
            .iter()
            .filter(|(_, t)| parse(t, Limits::default()).is_ok())
            .map(|(_, t)| t)
            .collect();
        assert!(
            valid.len() > MIN_LIBRARIES,
            "{} valid libraries",
            valid.len()
        );
        for round in 0..MUTATION_ROUNDS {
            let text = valid[rng.below(valid.len())];
            let at = rng.below(text.len());
            let damaged = match rng.below(DAMAGE_KINDS) {
                0 => text[..text.floor_char_boundary(at)].to_string(),
                1 => format!("{}{}", &text[..at], &text[at + 1..]),
                2 => format!("{}{}{}", &text[..at], &text[at..=at], &text[at..]),
                _ => format!(
                    "{}{}{}",
                    &text[..at],
                    JUNK[rng.below(JUNK.len())],
                    &text[at..]
                ),
            };
            if !damaged.is_char_boundary(0) {
                continue;
            }
            cases += 1;
            accepted += u64::from(compare(
                &damaged,
                &mut differences,
                &format!("mutation {round}"),
            ));
        }
        println!("flip-gate differential differences={differences} cases={cases}");
        println!("accepted {accepted}");
        assert_eq!(
            differences, 0,
            "the Vesper parser differs from the Rust parser"
        );
    }
}
