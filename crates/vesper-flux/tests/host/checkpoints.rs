pub mod observations;
use vesper_flux::*;
fn limits() -> Limits {
    Limits::default()
}
fn cp() -> CheckpointLimits {
    CheckpointLimits::default()
}
fn graph() -> Circuit {
    let mut b = CircuitBuilder::new(limits()).unwrap();
    let a = b.input(1).unwrap();
    let c = b.input(1).unwrap();
    let u = b.union(a, a).unwrap();
    let j = b.equijoin(u, c, 0, 0).unwrap();
    let out = b.equijoin(j, a, 0, 0).unwrap();
    b.finish(out).unwrap()
}
fn policy() -> CdcPolicy {
    CdcPolicy {
        bindings: vec![
            SourceBinding {
                partition_id: 3,
                schema_id: 10,
                input: 0,
                first_lsn: 0,
                weights: WeightPolicy::Unit,
            },
            SourceBinding {
                partition_id: 7,
                schema_id: 20,
                input: 1,
                first_lsn: 5,
                weights: WeightPolicy::NonZero,
            },
        ],
        max_batch_bytes: 4096,
        max_records: 32,
    }
}
fn executor() -> Executor {
    let mut e = graph().executor();
    e.bind_sources(&policy()).unwrap();
    e
}
fn header(partition: u32, schema: u16, lsn: u64, weight: i64) -> CdcHeader {
    CdcHeader {
        source_lsn: lsn,
        event_ts_ms: -55,
        z_weight: weight,
        partition_id: partition,
        schema_id: schema,
        flags: 0,
    }
}
fn batch(e: &Executor, a_lsn: u64, b_lsn: u64, wa: i64, wb: i64) -> Vec<u8> {
    let mut bytes = e.encode_cdc_record(header(3, 10, a_lsn, wa), &[2]).unwrap();
    bytes.extend(e.encode_cdc_record(header(7, 20, b_lsn, wb), &[2]).unwrap());
    bytes
}
fn resign(image: &mut [u8]) {
    let n = image.len() - 32;
    let checksum = blake3::hash(&image[..n]);
    image[n..].copy_from_slice(checksum.as_bytes());
}
fn single() -> Circuit {
    let mut b = CircuitBuilder::new(limits()).unwrap();
    let a = b.input(1).unwrap();
    b.finish(a).unwrap()
}
fn set(entries: &[(Vec<i64>, i64)]) -> ZSet {
    ZSet::consolidate(1, entries, limits()).unwrap()
}

#[test]
fn exact_32_byte_header_and_signed_wire_roundtrip() {
    observations::collect("exact_32_byte_header_and_signed_wire_roundtrip", || {
        let h = CdcHeader {
            source_lsn: 0x0102030405060708,
            event_ts_ms: i64::MIN,
            z_weight: -1,
            partition_id: 0x11223344,
            schema_id: 0x5566,
            flags: 0x7788,
        };
        let raw = h.encode();
        observations::sample("width", &raw.len());
        observations::sample("order", &(&raw[..8]));
        observations::sample("suffix", &(&raw[24..]));
        observations::pair("roundtrip", &(CdcHeader::decode(&raw).unwrap()), &h);
        for n in 0..32 {
            observations::sample("truncated", &(CdcHeader::decode(&raw[..n]).err()));
        }
        observations::sample("long", &(CdcHeader::decode(&[0; 33]).err()));
    });
}
#[test]
fn resume_shared_join_retractions_equals_uninterrupted_and_batch() {
    observations::collect(
        "resume_shared_join_retractions_equals_uninterrupted_and_batch",
        || {
            let mut uninterrupted = executor();
            let circuit = graph();
            let mut inputs = vec![ZSet::empty(1, limits()).unwrap(); 2];
            let mut integrated = ZSet::empty(3, limits()).unwrap();
            let mut resumed = None;
            let weights = [(1, 3), (1, -1), (-1, 2), (1, -3), (-1, -1), (-1, 1)];
            for (i, (wa, wb)) in weights.into_iter().enumerate() {
                let bytes = batch(&uninterrupted, i as u64, 5 + i as u64, wa, wb);
                let result = uninterrupted.ingest_cdc(&bytes).unwrap();
                observations::sample("count", &result.records);
                observations::sample("maxEvent", &result.max_event_ts_ms);
                inputs[0] = inputs[0].plus(&set(&[(vec![2], wa)]), limits()).unwrap();
                inputs[1] = inputs[1].plus(&set(&[(vec![2], wb)]), limits()).unwrap();
                integrated = integrated.plus(&result.delta, limits()).unwrap();
                observations::pair("integrated", &integrated, &circuit.batch(&inputs).unwrap());
                if let Some(e) = &mut resumed {
                    let e: &mut Executor = e;
                    observations::pair(
                        "delta",
                        &e.ingest_cdc(&bytes).unwrap().delta,
                        &result.delta,
                    );
                    observations::pair(
                        "materialized",
                        &e.materialized(),
                        &uninterrupted.materialized(),
                    );
                    observations::pair(
                        "image",
                        &(e.checkpoint(cp()).unwrap()),
                        &(uninterrupted.checkpoint(cp()).unwrap()),
                    );
                }
                if i == 2 {
                    let image = uninterrupted.checkpoint(cp()).unwrap();
                    let mut fresh = executor();
                    fresh.restore_checkpoint(&image, cp()).unwrap();
                    resumed = Some(fresh);
                }
            }
            let mut resumed = resumed.unwrap();
            observations::sample("ticks", &resumed.ticks());
            observations::sample("sourceThree", &resumed.next_source_lsn(3));
            observations::sample("sourceSeven", &resumed.next_source_lsn(7));
            observations::sample("empty", &resumed.materialized().is_empty());
            // A duplicated committed batch is rejected without changing checkpoint bytes.
            let before = resumed.checkpoint(cp()).unwrap();
            observations::sample(
                "duplicate",
                &(resumed.ingest_cdc(&batch(&resumed, 5, 10, 1, 1)).err()),
            );
            observations::pair("unchanged", &before, &(resumed.checkpoint(cp()).unwrap()));
        },
    );
}
#[test]
fn malformed_batches_and_failed_ticks_preserve_offsets_and_integrals() {
    observations::collect(
        "malformed_batches_and_failed_ticks_preserve_offsets_and_integrals",
        || {
            let mut e = executor();
            let before = e.checkpoint(cp()).unwrap();
            let valid = batch(&e, 0, 5, 1, 2);
            for n in 1..valid.len() {
                if n == 40 {
                    continue;
                }
                observations::sample("prefix", &e.ingest_cdc(&valid[..n]).err());
                observations::pair("prefixState", &before, &(e.checkpoint(cp()).unwrap()));
            }
            for (offset, value) in [(30, 1), (28, 99), (24, 9), (16, 0)] {
                let mut bad = valid.clone();
                bad[offset] = value;
                if offset == 16 {
                    bad[16..24].fill(0);
                }
                observations::sample("badField", &e.ingest_cdc(&bad).err());
                observations::pair("fieldState", &before, &(e.checkpoint(cp()).unwrap()));
            }
            let mut gap = valid.clone();
            gap[..8].copy_from_slice(&1u64.to_le_bytes());
            observations::sample("gap", &e.ingest_cdc(&gap).err());
            observations::sample("noRecords", &e.ingest_cdc(&[]).err());
            observations::sample("sourceMode", &e.tick(&TickInput { deltas: vec![] }));
            // Multiplication overflows at an actual differentiated join after decoding.
            let huge = batch(&e, 0, 5, 1, i64::MAX);
            observations::sample("overflow", &e.ingest_cdc(&huge).unwrap_err());
            observations::pair("failedState", &before, &(e.checkpoint(cp()).unwrap()));
            e.ingest_cdc(&valid).unwrap();
            observations::sample("ticks", &e.ticks());
            observations::sample("offset", &e.next_source_lsn(3));
        },
    );
}
#[test]
fn source_policy_offset_and_weight_edge_cases() {
    observations::collect("source_policy_offset_and_weight_edge_cases", || {
        let mut e = single().executor();
        let mut p = CdcPolicy {
            bindings: vec![SourceBinding {
                partition_id: 1,
                schema_id: 1,
                input: 0,
                first_lsn: u64::MAX,
                weights: WeightPolicy::Unit,
            }],
            max_batch_bytes: 40,
            max_records: 1,
        };
        e.bind_sources(&p).unwrap();
        let raw = [header(1, 1, u64::MAX, 1).encode().as_slice(), &[0; 8]].concat();
        observations::sample("overflow", &e.ingest_cdc(&raw).unwrap_err());
        observations::sample("maximum", &e.next_source_lsn(1));
        observations::sample(
            "arity",
            &(e.encode_cdc_record(header(1, 1, 0, 2), &[0]).err()),
        );
        observations::sample(
            "input",
            &(e.encode_cdc_record(header(1, 1, 0, 1), &[]).err()),
        );
        observations::sample("binding", &e.bind_sources(&p).err());
        p.bindings[0].first_lsn = 0;
        p.bindings.push(p.bindings[0].clone());
        observations::sample("foreign", &single().executor().bind_sources(&p).err());
        let mut e = executor();
        let mut raw = e.encode_cdc_record(header(3, 10, 0, 1), &[2]).unwrap();
        raw.extend(e.encode_cdc_record(header(3, 10, 0, -1), &[2]).unwrap());
        observations::sample("raw", &e.ingest_cdc(&raw).err());
        observations::sample("ticks", &e.ticks());
        // Two nonzero records can consolidate away while still committing their offsets.
        let mut raw = e.encode_cdc_record(header(3, 10, 0, 1), &[2]).unwrap();
        raw.extend(e.encode_cdc_record(header(3, 10, 1, -1), &[2]).unwrap());
        observations::sample("cancelled", &e.ingest_cdc(&raw).unwrap().delta.is_empty());
        observations::sample("offset", &e.next_source_lsn(3));
        e.checkpoint(cp()).unwrap();
    });
}
#[test]
fn checksums_truncation_version_and_complete_graph_identity_are_transactional() {
    observations::collect(
        "checksums_truncation_version_and_complete_graph_identity_are_transactional",
        || {
            let mut e = executor();
            e.ingest_cdc(&batch(&e, 0, 5, 1, 2)).unwrap();
            let image = e.checkpoint(cp()).unwrap();
            let before = image.clone();
            for n in 0..image.len() {
                observations::sample("prefix", &(e.restore_checkpoint(&image[..n], cp()).err()));
            }
            let mut bad = image.clone();
            let middle = bad.len() / 2;
            bad[middle] ^= 1;
            observations::sample("checksum", &(e.restore_checkpoint(&bad, cp()).err()));
            for offset in [0, 8, 10, 12] {
                let mut bad = image.clone();
                bad[offset] ^= 1;
                resign(&mut bad);
                observations::sample("header", &(e.restore_checkpoint(&bad, cp()).err()));
            }
            observations::pair("rollback", &before, &(e.checkpoint(cp()).unwrap()));
            observations::sample(
                "graph",
                &(graph().executor().restore_checkpoint(&image, cp()).err()),
            ); // expected CDC policy must be bound first
            let mut p = policy();
            p.bindings[0].schema_id = 11;
            let mut other = graph().executor();
            other.bind_sources(&p).unwrap();
            observations::sample("source", &(other.restore_checkpoint(&image, cp()).err()));
            // Same shape, different join key/constant/operator or output must not share identity.
            let mut b = CircuitBuilder::new(limits()).unwrap();
            let a = b.input(1).unwrap();
            let c = b.input(1).unwrap();
            let u = b.union(a, a).unwrap();
            let j = b.equijoin(u, c, 0, 0).unwrap();
            let mapped = b.map(a, vec![Field::Constant(2)]).unwrap();
            let out = b.equijoin(j, mapped, 0, 0).unwrap();
            let mut other = b.finish(out).unwrap().executor();
            other.bind_sources(&policy()).unwrap();
            observations::sample("mode", &(other.restore_checkpoint(&image, cp()).err()));
        },
    );
}
#[test]
fn canonical_rows_counts_and_semantic_state_validation_cannot_be_bypassed_by_rechecksum() {
    observations::collect(
        "canonical_rows_counts_and_semantic_state_validation_cannot_be_bypassed_by_rechecksum",
        || {
            let mut e = single().executor();
            e.tick(&TickInput {
                deltas: vec![set(&[(vec![1], 1), (vec![2], 2)])],
            })
            .unwrap();
            let image = e.checkpoint(cp()).unwrap();
            for (offset, bytes) in [
                (57, 2u32.to_le_bytes().to_vec()),
                (61, u64::MAX.to_le_bytes().to_vec()),
                (77, 0i64.to_le_bytes().to_vec()),
                (85, 1i64.to_le_bytes().to_vec()),
                (44, 0u64.to_le_bytes().to_vec()),
            ] {
                let mut bad = image.clone();
                bad[offset..offset + bytes.len()].copy_from_slice(&bytes);
                resign(&mut bad);
                observations::sample("record", &(e.restore_checkpoint(&bad, cp()).err()));
            }
            let mut bad = image[..image.len() - 32].to_vec();
            bad.push(0);
            bad.extend([0; 32]);
            resign(&mut bad);
            observations::sample("count", &(e.restore_checkpoint(&bad, cp()).err()));
            observations::pair("rollback", &(e.checkpoint(cp()).unwrap()), &image);
            let mut b = CircuitBuilder::new(limits()).unwrap();
            let a = b.input(1).unwrap();
            let root = b.union(a, a).unwrap();
            let mut e = b.finish(root).unwrap().executor();
            e.tick(&TickInput {
                deltas: vec![set(&[(vec![1], 1)])],
            })
            .unwrap();
            let image = e.checkpoint(cp()).unwrap();
            let mut bad = image.clone(); // second node starts after first node's 12+16 bytes
            bad[105..113].copy_from_slice(&9i64.to_le_bytes());
            resign(&mut bad);
            observations::sample("semantic", &(e.restore_checkpoint(&bad, cp())));
            observations::pair("state", &(e.checkpoint(cp()).unwrap()), &image);
        },
    );
}
#[test]
fn checkpoint_budgets_and_external_frontier_owners_are_not_restored() {
    observations::collect(
        "checkpoint_budgets_and_external_frontier_owners_are_not_restored",
        || {
            let mut e = executor();
            e.ingest_cdc(&batch(&e, 0, 5, 1, 2)).unwrap();
            let image = e.checkpoint(cp()).unwrap();
            for small in [
                CheckpointLimits {
                    max_bytes: 64,
                    ..cp()
                },
                CheckpointLimits {
                    max_total_rows: 0,
                    ..cp()
                },
                CheckpointLimits {
                    max_total_cells: 0,
                    ..cp()
                },
                CheckpointLimits {
                    max_nodes: 1,
                    ..cp()
                },
                CheckpointLimits {
                    max_sources: 0,
                    ..cp()
                },
                CheckpointLimits {
                    max_work: 0,
                    ..cp()
                },
            ] {
                observations::sample("smallWrite", &e.checkpoint(small).err());
                observations::sample("smallRead", &e.restore_checkpoint(&image, small).err());
            }
            let mut frontier = Frontier::new(0, 1).unwrap();
            let ticket = frontier.acquire(10).unwrap();
            e.restore_checkpoint(&image, cp()).unwrap();
            observations::sample("held", &frontier.live_holds());
            observations::sample("watermark", &frontier.watermark());
            frontier.retire(ticket).unwrap();
            observations::sample("retired", &frontier.live_holds());
            e.restore_checkpoint(&image, cp()).unwrap();
            observations::sample("restored", &frontier.live_holds());
        },
    );
}

#[test]
fn identity_covers_same_shape_predicates_constants_edges_output_and_limits() {
    observations::collect(
        "identity_covers_same_shape_predicates_constants_edges_output_and_limits",
        || {
            fn circuit(
                value: i64,
                constant: i64,
                edge: bool,
                output_input: bool,
                query_limits: Limits,
            ) -> Circuit {
                let mut b = CircuitBuilder::new(query_limits).unwrap();
                let a = b.input(1).unwrap();
                let f = b
                    .filter(a, Predicate::AtLeast { column: 0, value })
                    .unwrap();
                let m = b
                    .map(if edge { a } else { f }, vec![Field::Constant(constant)])
                    .unwrap();
                let u = b.union(m, m).unwrap();
                b.finish(if output_input { a } else { u }).unwrap()
            }
            let c = circuit(0, 7, false, false, limits());
            let mut live = c.executor();
            live.tick(&TickInput {
                deltas: vec![set(&[(vec![1], 1)])],
            })
            .unwrap();
            let image = live.checkpoint(cp()).unwrap();
            let mut fresh = circuit(0, 7, false, false, limits()).executor();
            fresh.restore_checkpoint(&image, cp()).unwrap();
            for other in [
                circuit(1, 7, false, false, limits()),
                circuit(0, 8, false, false, limits()),
                circuit(0, 7, true, false, limits()),
                circuit(0, 7, false, true, limits()),
                circuit(
                    0,
                    7,
                    false,
                    false,
                    Limits {
                        max_output: 4095,
                        ..limits()
                    },
                ),
            ] {
                observations::sample(
                    "identity",
                    &(other.executor().restore_checkpoint(&image, cp())),
                );
            }
        },
    );
}

#[test]
fn source_offsets_must_agree_with_ticks_even_after_valid_rechecksum() {
    observations::collect(
        "source_offsets_must_agree_with_ticks_even_after_valid_rechecksum",
        || {
            let mut e = executor();
            let image = e.checkpoint(cp()).unwrap();
            for next in [1u64, u64::MAX] {
                let mut bad = image.clone();
                bad[96..104].copy_from_slice(&next.to_le_bytes());
                resign(&mut bad);
                observations::sample("offsets", &(e.restore_checkpoint(&bad, cp())));
            }
            observations::pair("rollback", &(e.checkpoint(cp()).unwrap()), &image);
        },
    );
}

#[test]
fn ingestion_records_bytes_and_policy_limits_reject_transactionally() {
    observations::collect(
        "ingestion_records_bytes_and_policy_limits_reject_transactionally",
        || {
            let mut p = policy();
            p.max_records = 1;
            p.max_batch_bytes = 80;
            let mut e = graph().executor();
            e.bind_sources(&p).unwrap();
            let before = e.checkpoint(cp()).unwrap();
            let raw = batch(&e, 0, 5, 1, 1);
            observations::sample("records", &e.ingest_cdc(&raw).unwrap_err());
            let mut extra = raw.clone();
            extra.push(0);
            observations::sample("bytes", &e.ingest_cdc(&extra).unwrap_err());
            observations::pair("unchanged", &(e.checkpoint(cp()).unwrap()), &before);
            for bad in [
                CdcPolicy {
                    max_batch_bytes: 8 * 1024 * 1024 + 1,
                    ..policy()
                },
                CdcPolicy {
                    max_records: 65537,
                    ..policy()
                },
                CdcPolicy {
                    bindings: vec![],
                    ..policy()
                },
            ] {
                observations::sample("policy", &graph().executor().bind_sources(&bad).err());
            }
        },
    );
}

#[test]
fn failed_late_integral_and_decode_work_limits_do_not_commit_source_offsets() {
    observations::collect(
        "failed_late_integral_and_decode_work_limits_do_not_commit_source_offsets",
        || {
            let mut e = single().executor();
            let p = CdcPolicy {
                bindings: vec![SourceBinding {
                    partition_id: 1,
                    schema_id: 1,
                    input: 0,
                    first_lsn: 0,
                    weights: WeightPolicy::NonZero,
                }],
                max_batch_bytes: 1024,
                max_records: 8,
            };
            e.bind_sources(&p).unwrap();
            let first = e
                .encode_cdc_record(header(1, 1, 0, i64::MAX), &[1])
                .unwrap();
            e.ingest_cdc(&first).unwrap();
            let before = e.checkpoint(cp()).unwrap();
            let bad = e.encode_cdc_record(header(1, 1, 1, 1), &[1]).unwrap();
            observations::sample("overflow", &e.ingest_cdc(&bad).unwrap_err());
            observations::sample("offset", &e.next_source_lsn(1));
            observations::pair("unchanged", &(e.checkpoint(cp()).unwrap()), &before);
            let correction = e.encode_cdc_record(header(1, 1, 1, -1), &[1]).unwrap();
            e.ingest_cdc(&correction).unwrap();
            observations::sample("retry", &e.next_source_lsn(1));
            let mut b = CircuitBuilder::new(Limits {
                max_work: 0,
                ..limits()
            })
            .unwrap();
            let a = b.input(1).unwrap();
            let mut e = b.finish(a).unwrap().executor();
            e.bind_sources(&p).unwrap();
            observations::sample("work", &e.ingest_cdc(&first).unwrap_err());
            observations::sample("victimOffset", &e.next_source_lsn(1));
            observations::sample("ticks", &e.ticks());
            observations::sample("empty", &e.materialized().is_empty());
        },
    );
}

#[test]
fn checkpoint_preflights_exact_same_budget_restore_cost_before_emitting() {
    observations::collect(
        "checkpoint_preflights_exact_same_budget_restore_cost_before_emitting",
        || {
            let mut e = single().executor();
            let unchanged = e.checkpoint(cp()).unwrap();
            // Regression: the old writer charged only 23 identity + 1 state operations,
            // while restoring also needs nine metadata reads. It must not emit at 24.
            for work in [24, 32] {
                let tight = CheckpointLimits {
                    max_work: work,
                    ..cp()
                };
                observations::sample("limits", &e.checkpoint(tight));
                observations::pair("rollback", &(e.checkpoint(cp()).unwrap()), &unchanged);
            }
            let exact = CheckpointLimits {
                max_work: 33,
                ..cp()
            };
            let image = e.checkpoint(exact).unwrap();
            let mut restored = single().executor();
            restored.restore_checkpoint(&image, exact).unwrap();
            observations::pair("exact", &restored.checkpoint(exact).unwrap(), &image);
            // One width-one row requires exactly two more charged reads, checked before
            // allocating the row. Failed tight restores retain the live nonempty owner.
            e.tick(&TickInput {
                deltas: vec![set(&[(vec![7], 1)])],
            })
            .unwrap();
            let nonempty = e.checkpoint(cp()).unwrap();
            observations::sample(
                "emptyLimit",
                &(e.checkpoint(CheckpointLimits {
                    max_work: 34,
                    ..cp()
                })),
            );
            observations::sample(
                "restoreLimit",
                &(e.restore_checkpoint(
                    &nonempty,
                    CheckpointLimits {
                        max_work: 34,
                        ..cp()
                    },
                )),
            );
            observations::pair("nonempty", &(e.checkpoint(cp()).unwrap()), &nonempty);
            let exact = CheckpointLimits {
                max_work: 35,
                ..cp()
            };
            let image = e.checkpoint(exact).unwrap();
            restored.restore_checkpoint(&image, exact).unwrap();
            observations::pair("restored", &restored.materialized(), &e.materialized());
            observations::pair(
                "exactNonempty",
                &restored.checkpoint(exact).unwrap(),
                &image,
            );
            // The exact preflight also includes source policy fields/next offsets.
            let policy = CdcPolicy {
                bindings: vec![SourceBinding {
                    partition_id: 1,
                    schema_id: 1,
                    input: 0,
                    first_lsn: 0,
                    weights: WeightPolicy::Unit,
                }],
                max_batch_bytes: 1024,
                max_records: 8,
            };
            let mut source = single().executor();
            source.bind_sources(&policy).unwrap();
            let mut target = single().executor();
            target.bind_sources(&policy).unwrap();
            for (weight, boundary) in [(None, 50), (Some(1), 52)] {
                if let Some(weight) = weight {
                    let bytes = source
                        .encode_cdc_record(header(1, 1, 0, weight), &[7])
                        .unwrap();
                    source.ingest_cdc(&bytes).unwrap();
                }
                observations::sample(
                    "belowBoundary",
                    &(source.checkpoint(CheckpointLimits {
                        max_work: boundary - 1,
                        ..cp()
                    })),
                );
                let exact = CheckpointLimits {
                    max_work: boundary,
                    ..cp()
                };
                let image = source.checkpoint(exact).unwrap();
                target.restore_checkpoint(&image, exact).unwrap();
                observations::pair("exactBoundary", &target.checkpoint(exact).unwrap(), &image);
            }
        },
    );
}
