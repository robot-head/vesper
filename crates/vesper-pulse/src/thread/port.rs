//! The pool's threads with the pthread calls made from Vesper
//! (`vesper/src-linux/lib.ves`): Vesper creates, joins and names the thread,
//! and Rust boxes what it runs, catches its panic and keeps its result.
//!
//! A thread's closure is boxed and its address is the entry point's argument;
//! the entry point runs it, so no Rust code is on the stack below it but the
//! entry point itself. A scope joins every thread it started before it
//! returns, which is what lets a thread borrow from its caller's stack.
#![allow(unsafe_code)]
use crate::port::epoll as port;
use std::{
    ffi::c_void,
    io,
    marker::PhantomData,
    mem,
    panic::{self, AssertUnwindSafe},
    ptr,
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
    thread,
};

/// The stack a thread gets: `std::thread::Builder`'s default.
const STACK_BYTES: u64 = 2 * 1024 * 1024;
/// The bytes of a thread name the kernel keeps, short of the NUL.
const NAME_BYTES: usize = 15;
/// The bytes of a name's first word.
const WORD_BYTES: usize = 8;

type Job = Box<dyn FnOnce() + Send + 'static>;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What a thread leaves behind: its closure's result, or its panic.
struct Packet<T> {
    result: Mutex<Option<thread::Result<T>>>,
    /// Set when the thread panicked, and cleared when a join takes the panic.
    panicked: Arc<AtomicBool>,
}

/// The name `name` as the two little-endian words Vesper builds a thread name
/// from: its first `NAME_BYTES` bytes, then zeros.
fn name_words(name: &str) -> (u64, u64) {
    let mut bytes = [0u8; 2 * WORD_BYTES];
    let kept = name.len().min(NAME_BYTES);
    bytes[..kept].copy_from_slice(&name.as_bytes()[..kept]);
    let (lo, hi) = bytes.split_at(WORD_BYTES);
    (
        u64::from_le_bytes(lo.try_into().expect("a word")),
        u64::from_le_bytes(hi.try_into().expect("a word")),
    )
}

/// The thread's entry point: run the boxed closure `arg` points to.
extern "C" fn entry(arg: *mut c_void) -> *mut c_void {
    // SAFETY: `arg` is the `Box<Job>` that `start` leaked for this thread,
    // and only this thread receives it.
    let job = unsafe { Box::from_raw(arg.cast::<Job>()) };
    (*job)();
    ptr::null_mut()
}

/// Start a thread running `f` and return its handle and the packet its result
/// will be in.
///
/// # Safety
/// The caller must join the thread before anything `f` borrows ends, or `f`
/// must be `'static`.
unsafe fn start<'a, F, T>(name: String, f: F) -> io::Result<(u64, Arc<Packet<T>>)>
where
    F: FnOnce() -> T + Send + 'a,
    T: Send + 'a,
{
    let packet = Arc::new(Packet {
        result: Mutex::new(None),
        panicked: Arc::new(AtomicBool::new(false)),
    });
    let slot = Arc::clone(&packet);
    let job: Box<dyn FnOnce() + Send + 'a> = Box::new(move || {
        let (lo, hi) = name_words(&name);
        let _ = port::pool_thread_name_self(lo, hi);
        let result = panic::catch_unwind(AssertUnwindSafe(f));
        slot.panicked.store(result.is_err(), SeqCst);
        *lock(&slot.result) = Some(result);
    });
    // SAFETY: the caller joins the thread before `'a` ends.
    let job: Job = unsafe { mem::transmute::<Box<dyn FnOnce() + Send + 'a>, Job>(job) };
    let arg = Box::into_raw(Box::new(job));
    let entry_address = entry as extern "C" fn(*mut c_void) -> *mut c_void as usize as u64;
    let handle = port::pool_thread_spawn(entry_address, arg as usize as u64, STACK_BYTES);
    if handle & port::pool_thread_failed() != 0 {
        // SAFETY: no thread took `arg`.
        drop(unsafe { Box::from_raw(arg) });
        let errno = handle & u64::from(u32::MAX);
        return Err(io::Error::from_raw_os_error(errno as i32));
    }
    Ok((handle, packet))
}

/// Wait for the thread, then take its result.
fn finish<T>(handle: u64, packet: &Packet<T>) -> thread::Result<T> {
    let errno = port::pool_thread_join(handle);
    assert_eq!(errno, 0, "pthread_join failed with errno {errno}");
    lock(&packet.result)
        .take()
        .expect("a joined thread left no result")
}

/// A scope: the threads started in it, joined before it ends.
pub(crate) struct Scope<'scope, 'env: 'scope> {
    running: Mutex<Vec<(u64, Arc<AtomicBool>)>>,
    scope: PhantomData<&'scope mut &'scope ()>,
    env: PhantomData<&'env mut &'env ()>,
}

/// A thread started in a scope.
pub(crate) struct ScopedJoinHandle<'scope, T> {
    handle: u64,
    packet: Arc<Packet<T>>,
    running: &'scope Mutex<Vec<(u64, Arc<AtomicBool>)>>,
}

impl<T> ScopedJoinHandle<'_, T> {
    /// Wait for the thread and return what it returned or its panic.
    pub(crate) fn join(self) -> thread::Result<T> {
        lock(self.running).retain(|(handle, _)| *handle != self.handle);
        let result = finish(self.handle, &self.packet);
        if result.is_err() {
            self.packet.panicked.store(false, SeqCst);
        }
        result
    }
}

/// Run `f` with a scope whose threads are all joined before this returns.
pub(crate) fn scope<'env, F, T>(f: F) -> T
where
    F: for<'scope> FnOnce(&'scope Scope<'scope, 'env>) -> T,
{
    let scope = Scope {
        running: Mutex::new(Vec::new()),
        scope: PhantomData,
        env: PhantomData,
    };
    let result = panic::catch_unwind(AssertUnwindSafe(|| f(&scope)));
    let left = mem::take(&mut *lock(&scope.running));
    let mut panicked = false;
    for (handle, packet) in &left {
        let errno = port::pool_thread_join(*handle);
        assert_eq!(errno, 0, "pthread_join failed with errno {errno}");
        panicked |= packet.load(SeqCst);
    }
    match result {
        Err(payload) => panic::resume_unwind(payload),
        Ok(_) if panicked => panic!("a scoped thread panicked"),
        Ok(value) => value,
    }
}

/// Start a named thread in `scope`.
pub(crate) fn spawn_scoped<'scope, 'env, F, T>(
    scope: &'scope Scope<'scope, 'env>,
    name: String,
    f: F,
) -> io::Result<ScopedJoinHandle<'scope, T>>
where
    F: FnOnce() -> T + Send + 'scope,
    T: Send + 'scope,
{
    // SAFETY: `scope` joins every thread it started before it returns, and
    // `'scope` ends no later than that.
    let (handle, packet) = unsafe { start(name, f)? };
    lock(&scope.running).push((handle, Arc::clone(&packet.panicked)));
    Ok(ScopedJoinHandle {
        handle,
        packet,
        running: &scope.running,
    })
}

/// A thread that outlives the caller's stack.
pub(crate) struct JoinHandle<T> {
    handle: u64,
    packet: Arc<Packet<T>>,
    joined: bool,
}

impl<T> JoinHandle<T> {
    /// Wait for the thread and return what it returned or its panic.
    pub(crate) fn join(mut self) -> thread::Result<T> {
        self.joined = true;
        finish(self.handle, &self.packet)
    }
}

impl<T> Drop for JoinHandle<T> {
    fn drop(&mut self) {
        // A handle dropped unjoined lets its thread go, as std's does.
        if !self.joined {
            let _ = port::pool_thread_detach(self.handle);
        }
    }
}

/// Start a named thread that outlives the caller's stack.
pub(crate) fn spawn<F, T>(name: String, f: F) -> io::Result<JoinHandle<T>>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    // SAFETY: `f` and its result are `'static`.
    let (handle, packet) = unsafe { start(name, f)? };
    Ok(JoinHandle {
        handle,
        packet,
        joined: false,
    })
}
