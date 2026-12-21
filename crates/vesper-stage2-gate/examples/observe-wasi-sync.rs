//! Expose the descriptor type at each WASI sync call. The Vesper consumer
//! supplies the component and fault index and interprets the observations.
use wasmtime::component::{Component, Linker, Resource};
use wasmtime_wasi::filesystem::WasiFilesystemView;
use wasmtime_wasi::p2::bindings::sync::filesystem::types::{
    Descriptor, DescriptorType, ErrorCode, Host as TypesHost, HostDescriptor,
};

const ENTRY_INTERFACE: &str = "vesper:program/entry@0.1.0";
const FILESYSTEM: &str = "wasi:filesystem/types@0.2.12";
const SYNC: &str = "[method]descriptor.sync";
const WORK: &str = "/work";

struct Host {
    wasi: wasmtime_wasi::WasiCtx,
    table: wasmtime_wasi::ResourceTable,
    kinds: Vec<DescriptorType>,
    fail_at: usize,
}

impl wasmtime_wasi::WasiView for Host {
    fn ctx(&mut self) -> wasmtime_wasi::WasiCtxView<'_> {
        wasmtime_wasi::WasiCtxView {
            ctx: &mut self.wasi,
            table: &mut self.table,
        }
    }
}

/// Calls the entry `main` of `component` in `store` and returns its `u64`.
fn call_main(
    store: &mut wasmtime::Store<Host>,
    linker: &wasmtime::component::Linker<Host>,
    component: &wasmtime::component::Component,
) -> u64 {
    use wasmtime::component::Val;
    let instance = linker
        .instantiate(&mut *store, component)
        .expect("instantiate");
    let iface = instance
        .get_export_index(&mut *store, None, ENTRY_INTERFACE)
        .expect("entry interface");
    let main = instance
        .get_export_index(&mut *store, Some(&iface), "main")
        .expect("main");
    let func = instance.get_func(&mut *store, main).expect("main func");
    let mut results = [Val::U64(0)];
    func.call(&mut *store, &[], &mut results)
        .expect("call main");
    match results[0] {
        Val::U64(x) => x,
        ref other => panic!("unexpected result: {other:?}"),
    }
}

fn observe(
    mut caller: wasmtime::StoreContextMut<'_, Host>,
    (descriptor,): (Resource<Descriptor>,),
) -> wasmtime::Result<(Result<(), ErrorCode>,)> {
    let host = caller.data_mut();
    let kind = HostDescriptor::stat(
        &mut WasiFilesystemView::filesystem(host),
        Resource::new_borrow(descriptor.rep()),
    )
    .expect("stat descriptor before sync")
    .type_;
    host.kinds.push(kind);
    if host.kinds.len() == host.fail_at {
        return Ok((Err(ErrorCode::Io),));
    }
    let mut fs = WasiFilesystemView::filesystem(host);
    match HostDescriptor::sync(&mut fs, descriptor) {
        Ok(()) => Ok((Ok(()),)),
        Err(error) => {
            let code = TypesHost::convert_error_code(&mut fs, error)?;
            // Windows FlushFileBuffers denies directory handles.
            if cfg!(windows) && kind == DescriptorType::Directory && code == ErrorCode::Access {
                return Ok((Ok(()),));
            }
            Ok((Err(code),))
        }
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let component_path = args.next().expect("component path");
    let base = args.next().expect("host directory");
    let fail_at = args
        .next()
        .expect("sync fault index")
        .to_str()
        .expect("index")
        .parse()
        .expect("integer index");
    let engine = wasmtime::Engine::default();
    let component = Component::from_file(&engine, component_path).expect("component");
    let mut linker = Linker::<Host>::new(&engine);
    wasmtime_wasi::p2::add_to_linker_sync(&mut linker).expect("wasi");
    linker.allow_shadowing(true);
    linker
        .instance(FILESYSTEM)
        .expect("filesystem types")
        .func_wrap(SYNC, observe)
        .expect("observe descriptor sync");
    let mut builder = wasmtime_wasi::WasiCtxBuilder::new();
    builder
        .preopened_dir(base, WORK, wasmtime_wasi::FsPerms::ReadWrite)
        .expect("preopen");
    let mut store = wasmtime::Store::new(
        &engine,
        Host {
            wasi: builder.build(),
            table: wasmtime_wasi::ResourceTable::new(),
            kinds: Vec::new(),
            fail_at,
        },
    );
    let result = call_main(&mut store, &linker, &component);
    print!("{result}");
    for kind in &store.data().kinds {
        let name = match kind {
            DescriptorType::Directory => "directory",
            DescriptorType::RegularFile => "file",
            _ => "other",
        };
        print!(" {name}");
    }
    println!();
}
