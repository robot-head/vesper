//! SVD parsing, register model and MMIO hazard checks.

pub mod observations;
use vesper_silicon::hazard::*;
use vesper_silicon::svd::DeviceModel;

fn model() -> DeviceModel {
    DeviceModel::from_svd(include_str!("../../fixtures/vsim32.svd")).expect("fixture parses")
}

#[test]
fn fixture_parses_into_access_kinds() {
    observations::collect("svd/fixture_parses_into_access_kinds", || {
        let m = model();
        observations::sample("name", &m.name);
        let names: Vec<_> = m.peripherals.iter().map(|p| p.name.as_str()).collect();
        observations::pair(
            "peripherals",
            &names,
            &(["SPI1", "SPI2", "ETHMAC", "UART0"]),
        );

        let sr = m.register("SPI1.SR").unwrap();
        observations::sample("status", &sr.address);
        observations::sample("reset", &sr.reset_value);
        observations::sample("rxne", &(sr.field("RXNE").unwrap().access));
        observations::sample("crc", &(sr.field("CRCERR").unwrap().access));
        observations::sample("status_class", &sr.class());
        observations::sample("size", &(m.register("SPI1.DR").unwrap().size_bits));
        observations::pair(
            "mask",
            &(m.register("SPI1.CR1").unwrap().field("BR").unwrap().mask()),
            &(0b111 << 3),
        );

        // derivedFrom copies the register layout to the new base address.
        let spi2 = m.register("SPI2.SR").unwrap();
        observations::sample("second", &spi2.address);
        observations::pair("fields", &spi2.fields, &sr.fields);

        // Register-level modifiedWriteValues applies to every field.
        let irq = m.register("ETHMAC.IRQ_STATUS").unwrap();
        for f in &irq.fields {
            observations::sample("interrupt", &f.access);
        }
        // A register without fields gets one implicit full-width field.
        let id = m.register("ETHMAC.MAC_ID").unwrap();
        observations::sample("id_count", &id.fields.len());
        observations::sample("id_class", &id.class());

        let rx = m.register("UART0.RXDATA").unwrap();
        for f in &rx.fields {
            observations::sample("rx", &f.access);
        }
        observations::sample("read", &rx.class());
        observations::sample("tx", &(m.register("UART0.TXDATA").unwrap().class()));
        let ctrl = m.register("UART0.CTRL").unwrap();
        observations::sample("flush", &(ctrl.field("FLUSH").unwrap().access));
        observations::sample("control", &ctrl.class());
    });
}

#[test]
fn malformed_and_unsupported_svd_is_rejected() {
    observations::collect("svd/malformed_and_unsupported_svd_is_rejected", || {
        observations::sample("partial", &(DeviceModel::from_svd("<device>")).err());
        observations::sample("empty", &(DeviceModel::from_svd("")).err());
        let base = include_str!("../../fixtures/vsim32.svd");
        let zero_to_set = base.replacen(
            "<modifiedWriteValues>oneToSet</modifiedWriteValues>",
            "<modifiedWriteValues>zeroToSet</modifiedWriteValues>",
            1,
        );
        observations::sample("unsupported", &(DeviceModel::from_svd(&zero_to_set)).err());
        let read_set = base.replacen(
            "<readAction>clear</readAction>",
            "<readAction>set</readAction>",
            1,
        );
        observations::sample("read_set", &(DeviceModel::from_svd(&read_set)).err());
        let overlap = base.replacen(
            "<field><name>CPOL</name><bitOffset>1</bitOffset>",
            "<field><name>CPOL</name><bitOffset>0</bitOffset>",
            1,
        );
        observations::sample("overlap", &(DeviceModel::from_svd(&overlap)).err());
    });
}

fn op_rules(ops: &[MmioOp]) -> Vec<&'static str> {
    check_ops(&model(), "drv", ops)
        .into_iter()
        .map(|f| f.rule)
        .collect()
}

#[test]
fn trace_hazards() {
    observations::collect("svd/trace_hazards", || {
        let r = |s: &str| s.to_string();
        // Safe acknowledge of one pending bit.
        observations::sample(
            "acknowledge",
            &(op_rules(&[MmioOp::Write {
                reg: r("ETHMAC.IRQ_STATUS"),
                value: 1,
            }])
            .is_empty()),
        );
        // RMW of a W1C register clears every pending sibling.
        observations::pair(
            "hazard",
            &(op_rules(&[MmioOp::Modify {
                reg: r("ETHMAC.IRQ_STATUS"),
                clear: 0,
                set: 1,
            }])),
            &[RULE_RMW_W1C],
        );
        // RMW of a plain register is fine.
        observations::sample(
            "plain",
            &(op_rules(&[MmioOp::Modify {
                reg: r("SPI1.CR1"),
                clear: 0,
                set: 1 << 6,
            }])
            .is_empty()),
        );
        // Read-to-clear must be consumed explicitly.
        observations::pair(
            "consume_required",
            &(op_rules(&[MmioOp::Read {
                reg: r("UART0.RXDATA"),
            }])),
            &[RULE_RC_READ],
        );
        observations::sample(
            "consumed",
            &(op_rules(&[MmioOp::Consume {
                reg: r("UART0.RXDATA"),
            }])
            .is_empty()),
        );
        // Writes to read-only bits / registers.
        observations::pair(
            "readonly",
            &(op_rules(&[MmioOp::Write {
                reg: r("ETHMAC.MAC_ID"),
                value: 0,
            }])),
            &[RULE_WRITE_RO],
        );
        observations::pair(
            "reserved",
            &(op_rules(&[MmioOp::Write {
                reg: r("UART0.CTRL"),
                value: 0x10,
            }])),
            &[RULE_WRITE_RO],
        );
        observations::sample(
            "writable",
            &(op_rules(&[MmioOp::Write {
                reg: r("UART0.CTRL"),
                value: 0x101,
            }])
            .is_empty()),
        );
        observations::pair(
            "transmit",
            &(op_rules(&[MmioOp::Read {
                reg: r("UART0.TXDATA"),
            }])),
            &[RULE_READ_WO],
        );
        observations::pair(
            "range",
            &(op_rules(&[MmioOp::Write {
                reg: r("SPI1.DR"),
                value: 0x1_0000,
            }])),
            &[RULE_RANGE],
        );
        observations::pair(
            "unknown",
            &(op_rules(&[MmioOp::Read { reg: r("NOPE.X") }])),
            &[RULE_UNKNOWN],
        );
        let f = check_ops(
            &model(),
            "drv",
            &[
                MmioOp::Read { reg: r("SPI1.SR") },
                MmioOp::Modify {
                    reg: r("SPI1.SR"),
                    clear: 0,
                    set: 0,
                },
            ],
        );
        observations::sample("hazards", &f.len());
        observations::sample("instruction", &f[0].inst);
    });
}
