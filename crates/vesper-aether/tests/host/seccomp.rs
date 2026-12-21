//! The VMM seccomp-bpf profile: compiled program semantics (interpreter, both
//! architectures) and, on Linux, a live install in a child process.
mod observe;
use vesper_aether::seccomp::*;

fn data(arch: Arch, nr: u32, args: [u64; 6]) -> SeccompData {
    SeccompData {
        nr,
        arch: arch.audit(),
        instruction_pointer: 0x40_0000,
        args,
    }
}

const EPERM: u16 = 1;
const NUMBER_LIMIT: u32 = 1024;
const HIGH_WORD: u64 = 0xffff_ffff_0000_0000;
const TCGETS: u64 = 0x5401;
const CREATE_VM: u64 = 0xae01;
const AUDIT_I386: u32 = 0x4000_0003;
const X32_BIT: u32 = 0x4000_0000;

#[test]
fn compiled_profile_allows_exactly_the_allowlist() {
    let mut t = observe::start();
    for arch in [Arch::X86_64, Arch::Aarch64] {
        let profile = SeccompProfile::vmm(arch, DefaultAction::Errno(EPERM));
        let prog = profile.compile().unwrap();
        validate(&prog).unwrap();
        let run = |nr, args| evaluate(&prog, &data(arch, nr, args)).unwrap();
        t.words(&[profile.allowed.len() as u64]);
        for s in &profile.allowed {
            let number = s.number(arch).unwrap();
            t.words(&[number.into(), run(number, [0; 6]).into()]);
        }
        for s in [
            Syscall::Openat,
            Syscall::Socket,
            Syscall::Execve,
            Syscall::Getpid,
            Syscall::Ptrace,
        ] {
            t.words(&[run(s.number(arch).unwrap(), [0; 6]).into()]);
        }
        // Every number not in the allowlist is denied (exhaustive over 0..1024).
        let ioctl = Syscall::Ioctl.number(arch).unwrap();
        t.words(&[ioctl.into()]);
        for nr in 0..NUMBER_LIMIT {
            if nr != ioctl {
                t.words(&[run(nr, [0; 6]).into()]);
            }
        }
        // ioctl: only the listed requests, compared on the low 32 bits.
        t.words(&[profile.ioctl_requests.len() as u64]);
        for &req in &profile.ioctl_requests {
            let low = u64::from(req);
            t.words(&[
                run(ioctl, [3, low, 0, 0, 0, 0]).into(),
                run(ioctl, [3, HIGH_WORD | low, 0, 0, 0, 0]).into(),
            ]);
        }
        for req in [TCGETS, CREATE_VM] {
            t.words(&[run(ioctl, [3, req, 0, 0, 0, 0]).into()]);
        }
        // Another audit arch is killed outright.
        let other = SeccompData {
            arch: AUDIT_I386,
            ..data(arch, 0, [0; 6])
        };
        t.words(&[evaluate(&prog, &other).unwrap().into()]);
        let kill = SeccompProfile::vmm(arch, DefaultAction::KillProcess)
            .compile()
            .unwrap();
        t.words(&[evaluate(
            &kill,
            &data(arch, Syscall::Execve.number(arch).unwrap(), [0; 6]),
        )
        .unwrap()
        .into()]);
    }
    // x32 ABI numbers (bit 30 set) never match on x86_64.
    let prog = SeccompProfile::vmm(Arch::X86_64, DefaultAction::Errno(EPERM))
        .compile()
        .unwrap();
    t.words(&[evaluate(&prog, &data(Arch::X86_64, X32_BIT, [0; 6]))
        .unwrap()
        .into()]);
    t.verdict("compiled_profile_allows_exactly_the_allowlist");
}

#[test]
fn malformed_programs_are_rejected() {
    let mut t = observe::start();
    let ret = SockFilter {
        code: BPF_RET_K,
        jt: 0,
        jf: 0,
        k: SECCOMP_RET_ALLOW,
    };
    let mut record =
        |program: &[SockFilter]| t.bytes(format!("{:?}", validate(program)).as_bytes());
    record(&[]);
    record(&[
        SockFilter {
            code: BPF_JMP_JEQ_K,
            jt: 5,
            jf: 0,
            k: 0,
        },
        ret,
    ]);
    record(&[
        SockFilter {
            code: BPF_LD_W_ABS,
            jt: 0,
            jf: 0,
            k: 64,
        },
        ret,
    ]);
    record(&[
        SockFilter {
            code: BPF_LD_W_ABS,
            jt: 0,
            jf: 0,
            k: 2,
        },
        ret,
    ]);
    record(&[
        SockFilter {
            code: 0x07,
            jt: 0,
            jf: 0,
            k: 0,
        },
        ret,
    ]);
    record(&[SockFilter {
        code: BPF_LD_W_ABS,
        jt: 0,
        jf: 0,
        k: 0,
    }]);
    record(&vec![ret; BPF_MAXINSNS + 1]);
    let mut p = SeccompProfile::vmm(Arch::X86_64, DefaultAction::KillProcess);
    p.allowed.push(Syscall::Ioctl);
    t.bytes(format!("{:?}", p.compile()).as_bytes());
    // A profile too large for 8-bit jump offsets is refused, not truncated.
    let mut p = SeccompProfile::vmm(Arch::X86_64, DefaultAction::KillProcess);
    p.ioctl_requests = (0..400).collect();
    t.bytes(format!("{:?}", p.compile()).as_bytes());
    // Encoding is 8 bytes per instruction.
    t.words(&[encode(&[ret, ret]).len() as u64]);
    t.verdict("malformed_programs_are_rejected");
}

#[cfg(target_os = "linux")]
#[test]
fn syscall_numbers_match_libc_on_this_host() {
    let arch = Arch::host().unwrap();
    let pairs: &[(Syscall, libc::c_long)] = &[
        (Syscall::Read, libc::SYS_read),
        (Syscall::Write, libc::SYS_write),
        (Syscall::Readv, libc::SYS_readv),
        (Syscall::Writev, libc::SYS_writev),
        (Syscall::Pread64, libc::SYS_pread64),
        (Syscall::Pwrite64, libc::SYS_pwrite64),
        (Syscall::Close, libc::SYS_close),
        (Syscall::Ioctl, libc::SYS_ioctl),
        (Syscall::Ppoll, libc::SYS_ppoll),
        (Syscall::EpollPwait, libc::SYS_epoll_pwait),
        (Syscall::Eventfd2, libc::SYS_eventfd2),
        (Syscall::Futex, libc::SYS_futex),
        (Syscall::Mmap, libc::SYS_mmap),
        (Syscall::Munmap, libc::SYS_munmap),
        (Syscall::Mprotect, libc::SYS_mprotect),
        (Syscall::Madvise, libc::SYS_madvise),
        (Syscall::Brk, libc::SYS_brk),
        (Syscall::RtSigreturn, libc::SYS_rt_sigreturn),
        (Syscall::RtSigprocmask, libc::SYS_rt_sigprocmask),
        (Syscall::Sigaltstack, libc::SYS_sigaltstack),
        (Syscall::Exit, libc::SYS_exit),
        (Syscall::ExitGroup, libc::SYS_exit_group),
        (Syscall::ClockGettime, libc::SYS_clock_gettime),
        (Syscall::SchedYield, libc::SYS_sched_yield),
        (Syscall::Getrandom, libc::SYS_getrandom),
        (Syscall::Gettid, libc::SYS_gettid),
        (Syscall::Tgkill, libc::SYS_tgkill),
        (Syscall::Openat, libc::SYS_openat),
        (Syscall::Socket, libc::SYS_socket),
        (Syscall::Execve, libc::SYS_execve),
        (Syscall::Getpid, libc::SYS_getpid),
        (Syscall::Ptrace, libc::SYS_ptrace),
    ];
    let mut t = observe::start();
    for &(s, n) in pairs {
        t.words(&[s.number(arch).unwrap().into(), u64::try_from(n).unwrap()]);
    }
    t.verdict("syscall_numbers_match_libc_on_this_host");
}

/// Child half of the live test: installs the profile (default EPERM) and
/// reports what each probe returned. Does nothing unless re-executed.
#[test]
fn seccomp_child() {
    if std::env::var_os("VESPER_SECCOMP_CHILD").is_none() {
        return;
    }
    use vesper_aether::host::{SeccompProbe, install_seccomp, seccomp_probe};
    let arch = Arch::host().unwrap();
    let prog = SeccompProfile::vmm(arch, DefaultAction::Errno(EPERM))
        .compile()
        .unwrap();
    let before = seccomp_probe(SeccompProbe::Getpid);
    if let Err(e) = install_seccomp(&prog) {
        println!("\nSECCOMP-UNAVAILABLE {e:?}");
        std::process::exit(0);
    }
    let getpid = seccomp_probe(SeccompProbe::Getpid);
    let socket = seccomp_probe(SeccompProbe::Socket);
    let kvm_run = seccomp_probe(SeccompProbe::Ioctl(ioctl::KVM_RUN));
    let tcgets = seccomp_probe(SeccompProbe::Ioctl(0x5401));
    println!(
        "\nSECCOMP-RESULT before={before} getpid={getpid} socket={socket} kvm_run={kvm_run} tcgets={tcgets}"
    );
    std::process::exit(0);
}

#[test]
fn live_filter_in_a_child_process() {
    if !cfg!(target_os = "linux") || Arch::host().is_none() {
        eprintln!("seccomp live install: unsupported platform");
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let out = match std::process::Command::new(exe)
        .args([
            "--exact",
            "seccomp_child",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("VESPER_SECCOMP_CHILD", "1")
        .output()
    {
        Ok(out) => out,
        Err(e) => {
            assert!(std::env::var_os("VESPER_REQUIRE_SECCOMP").is_none(), "{e}");
            eprintln!("seccomp live install: could not re-execute the test binary: {e}");
            return;
        }
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout
        .lines()
        .find_map(|l| l.find("SECCOMP-").map(|i| &l[i..]))
        .unwrap_or_else(|| {
            panic!(
                "child printed no result: {stdout} {}",
                String::from_utf8_lossy(&out.stderr)
            )
        });
    eprintln!("{line}");
    if line.starts_with("SECCOMP-UNAVAILABLE") {
        assert!(
            std::env::var_os("VESPER_REQUIRE_SECCOMP").is_none(),
            "{line}"
        );
        return;
    }
    let field = |k: &str| -> i64 {
        line.split_whitespace()
            .find_map(|w| w.strip_prefix(&format!("{k}=")))
            .unwrap()
            .parse()
            .unwrap()
    };
    let mut t = observe::start();
    t.words(&[
        field("before") as u64,
        field("getpid") as u64,
        field("socket") as u64,
        field("kvm_run") as u64,
        field("tcgets") as u64,
    ]);
    t.verdict("live_filter_in_a_child_process");
}

#[test]
fn aarch64_profile_allows_the_arm_kvm_run_loop_only() {
    let mut t = observe::start();
    let profile = SeccompProfile::vmm(Arch::Aarch64, DefaultAction::Errno(EPERM));
    let prog = profile.compile().unwrap();
    let ioctl_nr = Syscall::Ioctl.number(Arch::Aarch64).unwrap();
    let run = |req: u32| {
        evaluate(
            &prog,
            &data(Arch::Aarch64, ioctl_nr, [3, u64::from(req), 0, 0, 0, 0]),
        )
        .unwrap()
    };
    for req in [
        ioctl::KVM_RUN,
        ioctl::KVM_GET_ONE_REG,
        ioctl::KVM_SET_ONE_REG,
        ioctl::KVM_IRQ_LINE,
        ioctl::KVM_SIGNAL_MSI,
        ioctl::UFFDIO_CONTINUE,
    ] {
        t.words(&[run(req).into()]);
    }
    // The x86 register calls mean nothing on AArch64 and are not allowed.
    for req in [ioctl::KVM_GET_REGS, ioctl::KVM_SET_SREGS] {
        t.words(&[run(req).into()]);
    }
    let x86 = SeccompProfile::vmm(Arch::X86_64, DefaultAction::Errno(EPERM));
    t.words(&[x86.ioctl_requests.contains(&ioctl::KVM_GET_ONE_REG).into()]);
    // KillThread compiles to SECCOMP_RET_KILL_THREAD for denied calls.
    let kt = SeccompProfile::vmm(Arch::Aarch64, DefaultAction::KillThread)
        .compile()
        .unwrap();
    let getpid = Syscall::Getpid.number(Arch::Aarch64).unwrap();
    t.words(&[evaluate(&kt, &data(Arch::Aarch64, getpid, [0; 6]))
        .unwrap()
        .into()]);
    t.verdict("aarch64_profile_allows_the_arm_kvm_run_loop_only");
}

#[test]
fn arm_kvm_ioctl_numbers_follow_the_generic_ioc_encoding() {
    let mut t = observe::start();
    t.words(&[
        ioctl::KVM_GET_ONE_REG.into(),
        ioctl::KVM_SET_ONE_REG.into(),
        ioctl::KVM_SIGNAL_MSI.into(),
        ioctl::KVM_IRQ_LINE.into(),
    ]);
    t.verdict("arm_kvm_ioctl_numbers_follow_the_generic_ioc_encoding");
}

/// Child half of the VMM-thread tests. Does nothing unless re-executed.
#[test]
fn vmm_thread_child() {
    let Some(mode) = std::env::var_os("VESPER_VMM_CHILD") else {
        return;
    };
    use std::time::Duration;
    use vesper_aether::host::{SeccompProbe, seccomp_probe};
    use vesper_aether::vmm_thread::{VmmSpawnError, VmmWaitError, spawn_vmm_thread};
    let arch = Arch::host().unwrap();
    let program = |default| SeccompProfile::vmm(arch, default).compile().unwrap();
    if mode == "kill-process" {
        let t = spawn_vmm_thread("vmm-kp", program(DefaultAction::KillProcess), || {
            seccomp_probe(SeccompProbe::Getpid)
        });
        if let Err(e) = t {
            println!("\nVMM-UNAVAILABLE {e:?}");
            std::process::exit(0);
        }
        std::thread::sleep(Duration::from_secs(5));
        println!("\nVMM-SURVIVED");
        std::process::exit(0);
    }
    // Allowed work runs and returns under the profile.
    let ok = match spawn_vmm_thread("vmm-ok", program(DefaultAction::KillThread), || {
        (
            seccomp_probe(SeccompProbe::Ioctl(ioctl::KVM_RUN)),
            std::thread::current().name().map(str::to_owned),
        )
    }) {
        Ok(t) => t,
        Err(VmmSpawnError::Install(e)) => {
            println!("\nVMM-UNAVAILABLE {e:?}");
            std::process::exit(0);
        }
        Err(e) => panic!("{e:?}"),
    };
    let (kvm_run, name) = ok.wait(Duration::from_secs(10)).unwrap();
    // A denied call kills the VMM thread; the process carries on.
    let denied = spawn_vmm_thread("vmm-denied", program(DefaultAction::KillThread), || {
        seccomp_probe(SeccompProbe::Getpid)
    })
    .unwrap();
    let outcome = denied.wait(Duration::from_secs(10));
    let killed = outcome == Err(VmmWaitError::Killed);
    let alive = denied.is_alive();
    // The filter bound only the VMM threads: this thread may still getpid.
    let main_getpid = seccomp_probe(SeccompProbe::Getpid);
    println!(
        "\nVMM-RESULT kvm_run={kvm_run} name={} killed={killed} alive={alive:?} main_getpid={main_getpid}",
        name.unwrap_or_default()
    );
    std::process::exit(0);
}

fn run_vmm_child(mode: &str) -> Option<std::process::Output> {
    let exe = std::env::current_exe().unwrap();
    match std::process::Command::new(exe)
        .args([
            "--exact",
            "vmm_thread_child",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("VESPER_VMM_CHILD", mode)
        .output()
    {
        Ok(out) => Some(out),
        Err(e) => {
            assert!(std::env::var_os("VESPER_REQUIRE_SECCOMP").is_none(), "{e}");
            eprintln!("VMM thread: could not re-execute the test binary: {e}");
            None
        }
    }
}

fn result_line(out: &std::process::Output, tag: &str) -> Option<String> {
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .find_map(|l| l.find(tag).map(|i| l[i..].to_owned()))
}

#[test]
fn denied_syscall_kills_the_vmm_thread_and_not_the_process() {
    if !cfg!(target_os = "linux") || Arch::host().is_none() {
        eprintln!("VMM thread seccomp: unsupported platform");
        return;
    }
    let Some(out) = run_vmm_child("kill-thread") else {
        return;
    };
    if let Some(line) = result_line(&out, "VMM-UNAVAILABLE") {
        assert!(
            std::env::var_os("VESPER_REQUIRE_SECCOMP").is_none(),
            "{line}"
        );
        eprintln!("{line}");
        return;
    }
    let line = result_line(&out, "VMM-RESULT").unwrap_or_else(|| {
        panic!(
            "child printed no result: {:?} {} {}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    eprintln!("{line}");
    let field = |k: &str| -> String {
        line.split_whitespace()
            .find_map(|w| w.strip_prefix(&format!("{k}=")))
            .unwrap()
            .to_owned()
    };
    let mut t = observe::start();
    t.words(&[out.status.success().into()]);
    for key in ["kvm_run", "name", "killed", "alive"] {
        t.bytes(field(key).as_bytes());
    }
    t.words(&[field("main_getpid").parse::<i64>().unwrap() as u64]);
    t.verdict("denied_syscall_kills_the_vmm_thread_and_not_the_process");
}

#[test]
fn kill_process_default_takes_the_whole_vmm_down_with_sigsys() {
    if !cfg!(target_os = "linux") || Arch::host().is_none() {
        return;
    }
    let Some(out) = run_vmm_child("kill-process") else {
        return;
    };
    if let Some(line) = result_line(&out, "VMM-UNAVAILABLE") {
        assert!(
            std::env::var_os("VESPER_REQUIRE_SECCOMP").is_none(),
            "{line}"
        );
        return;
    }
    let mut t = observe::start();
    t.words(&[result_line(&out, "VMM-SURVIVED").is_some().into()]);
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        t.words(&[out.status.signal().unwrap_or_default() as u64]);
    }
    t.verdict("kill_process_default_takes_the_whole_vmm_down_with_sigsys");
}
