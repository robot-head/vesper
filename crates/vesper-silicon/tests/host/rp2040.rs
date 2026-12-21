//! The vendor RP2040 SVD: parse, access classes, hazards (trace) and the
//! generated typestate accessors.

pub mod observations;
use vesper_silicon::hazard::{MmioOp, RULE_RC_READ, RULE_RMW_W1C, check_ops};
use vesper_silicon::mmio::{ConsumeWrite, Reg, SimBus};
use vesper_silicon::pac::{PacOptions, generate_rust};
use vesper_silicon::svd::{DeviceModel, FieldAccess};

const SVD: &str = include_str!("../../fixtures/rp2040/RP2040.svd");
const PAC: &str = include_str!("../../fixtures/rp2040/pac.rs");

/// The checked-in accessors, compiled against this crate.
#[allow(dead_code)]
mod pac {
    include!("../../fixtures/rp2040/pac.rs");
}

fn model() -> DeviceModel {
    DeviceModel::from_svd(SVD).expect("RP2040.svd parses")
}

fn pac_options() -> PacOptions {
    PacOptions {
        peripherals: Some(["ADC", "SIO", "TIMER", "UART0"].map(String::from).to_vec()),
        source: "Source: fixtures/rp2040/RP2040.svd (Raspberry Pi pico-sdk 079c6f3, BSD-3-Clause)."
            .to_string(),
        ..PacOptions::default()
    }
}

#[test]
fn the_whole_vendor_file_parses_into_the_model() {
    observations::collect("rp2040/the_whole_vendor_file_parses_into_the_model", || {
        let m = model();
        observations::sample("name", &m.name);
        observations::sample("peripherals", &m.peripherals.len());
        let regs: Vec<_> = m.peripherals.iter().flat_map(|p| &p.registers).collect();
        observations::sample("registers", &regs.len());
        // Every register has its own address (no aliasing in the SimBus).
        let addrs: std::collections::BTreeSet<_> = regs.iter().map(|r| r.address).collect();
        observations::pair("addresses", &addrs.len(), &regs.len());
        let fields = || regs.iter().flat_map(|r| &r.fields);
        // 302 oneToClear fields in the XML, plus the copies in derived
        // peripherals (UART1, SPI1, I2C1, PIO1 ...) after expansion.
        let w1c = fields()
            .filter(|f| f.access == FieldAccess::Write1ToClear)
            .count();
        observations::sample("write_one", &w1c);
        observations::sample(
            "consuming",
            &(fields().filter(|f| f.access.consuming_read()).count()),
        );
        for f in fields() {
            observations::sample("read_clear", &f.access);
        }
        // derivedFrom: UART1 has UART0's layout at its own base.
        let u0 = m.peripheral("UART0").unwrap();
        let u1 = m.peripheral("UART1").unwrap();
        observations::pair("lengths", &u0.registers.len(), &u1.registers.len());
        observations::pair(
            "address",
            &(m.register("UART1.UARTDR").unwrap().address),
            &u1.base_address,
        );
    });
}

#[test]
fn access_classes_of_real_registers() {
    observations::collect("rp2040/access_classes_of_real_registers", || {
        let m = model();
        let class = |p: &str| m.register(p).unwrap().class();
        // ADC FIFO control/status: EN/SHIFT/ERR are read-write, OVER/UNDER W1C.
        let fcs = m.register("ADC.FCS").unwrap();
        observations::sample("over", &(fcs.field("OVER").unwrap().access));
        observations::sample("under", &(fcs.field("UNDER").unwrap().access));
        observations::sample("enabled", &(fcs.field("EN").unwrap().access));
        observations::sample("flags", &class("ADC.FCS"));
        // Reading the ADC FIFO pops it; it is read-only.
        observations::sample("fifo", &class("ADC.FIFO"));
        observations::sample("sio", &class("SIO.FIFO_RD"));
        // TIMELR latches TIMEHR when read.
        observations::sample("timer", &class("TIMER.TIMELR"));
        // UART/SPI data registers and hardware spinlocks: consuming read, plain write.
        observations::sample("uart", &class("UART0.UARTDR"));
        observations::sample("spi", &class("SPI0.SSPDR"));
        observations::sample("spin", &class("SIO.SPINLOCK7"));
        observations::sample("transmit", &class("SIO.FIFO_WR"));
        observations::sample("interrupt", &class("TIMER.INTR"));
        observations::sample("control", &class("ADC.CS")); // ERR_STICKY
        observations::sample("divider", &class("ADC.DIV"));
    });
}

#[test]
fn hazards_on_real_registers_in_traces() {
    observations::collect("rp2040/hazards_on_real_registers_in_traces", || {
        let m = model();
        let ops = vec![
            // Setting EN by read-modify-write acknowledges pending OVER/UNDER.
            MmioOp::Modify {
                reg: "ADC.FCS".into(),
                clear: 0,
                set: 1,
            },
            // Peeking the FIFO pops a sample.
            MmioOp::Read {
                reg: "ADC.FIFO".into(),
            },
            MmioOp::Read {
                reg: "SIO.SPINLOCK0".into(),
            },
            // The accepted shapes.
            MmioOp::Consume {
                reg: "ADC.FIFO".into(),
            },
            MmioOp::Write {
                reg: "ADC.FCS".into(),
                value: 1 << 11,
            },
            MmioOp::Write {
                reg: "SIO.SPINLOCK0".into(),
                value: 1,
            },
        ];
        let f = check_ops(&m, "adc_drain", &ops);
        // Any write to the read-only FIFO, even of zero, is flagged.
        let w = check_ops(
            &m,
            "poke",
            &[MmioOp::Write {
                reg: "ADC.FIFO".into(),
                value: 0,
            }],
        );
        observations::sample("writes", &w.len());
        observations::pair("rule", &w[0].rule, &(vesper_silicon::hazard::RULE_WRITE_RO));
        let rules: Vec<_> = f.iter().map(|x| (x.inst, x.rule)).collect();
        observations::pair(
            "hazards",
            &rules,
            &([
                (Some(0), RULE_RMW_W1C),
                (Some(1), RULE_RC_READ),
                (Some(2), RULE_RC_READ),
            ]),
        );
        observations::sample("fields", &f[0].message);
        observations::sample("under", &f[0].message);
    });
}

#[test]
fn generated_accessors_are_up_to_date() {
    let fresh = generate_rust(&model(), &pac_options()).unwrap();
    if std::env::var_os("VESPER_REGEN_PAC").is_some() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        std::fs::write(dir.join("fixtures/rp2040/pac.rs"), &fresh).unwrap();
        return;
    }
    observations::collect("rp2040/generated_accessors_are_up_to_date", || {
        observations::bytes("fresh", fresh.as_bytes(), PAC.as_bytes());
        // The whole device generates without identifier collisions.
        let all = generate_rust(&model(), &PacOptions::default()).unwrap();
        observations::sample("modules", &(all.matches("\npub mod ").count()));
    });
}

#[test]
fn generated_accessors_drive_the_software_bus() {
    observations::collect("rp2040/generated_accessors_drive_the_software_bus", || {
        let bus = SimBus::new(&model());
        let adc = pac::adc::Adc::take(&bus).unwrap();
        observations::sample("duplicate", &(pac::adc::Adc::take(&bus)).err());
        // Both FIFO error flags pending plus EN set; acknowledge OVER only.
        adc.fcs.write_clear_mask(0).unwrap_err();
        bus.borrow_mut()
            .hw_set(
                pac::adc::fcs::PATH,
                pac::adc::fcs::OVER_MASK | pac::adc::fcs::UNDER_MASK | pac::adc::fcs::EN_MASK,
            )
            .unwrap();
        adc.fcs.write_clear_mask(pac::adc::fcs::OVER_MASK).unwrap();
        let v = adc.fcs.read();
        observations::sample("over", &(v & pac::adc::fcs::OVER_MASK));
        observations::sample("under", &(v & pac::adc::fcs::UNDER_MASK));
        observations::sample("enabled", &(v & pac::adc::fcs::EN_MASK));
        observations::sample("shift", &(pac::adc::fcs::OVER_SHIFT));
        observations::sample("base", &(pac::adc::BASE_ADDRESS));

        let uart = pac::uart0::Uart0::take(&bus).unwrap();
        uart.uartdr.write(0x41).unwrap();
        let _ = uart.uartdr.consume();
        let sio = pac::sio::Sio::take(&bus).unwrap();
        let _claimed = sio.spinlock3.consume();
        sio.spinlock3.write(1).unwrap();
        let _ = sio.fifo_rd.consume();
        let timer = pac::timer::Timer::take(&bus).unwrap();
        let _ = timer.timelr.consume();
        let _ = timer.timehr.read();

        // Binding a register with the wrong class fails at run time too.
        observations::sample("class", &(Reg::<ConsumeWrite>::bind(&bus, "ADC.CS")).err());
    });
}
