pub mod verdict;
use std::collections::BTreeMap;
use verdict::{Trace, observe};
use vesper_quarry::{DataSet, HermeticCatalog, Limits, ParamDef, RelPlan, ScalarType, Value};

fn catalog() -> HermeticCatalog {
    let mut c = HermeticCatalog::default();
    c.apply_ddl("CREATE TABLE people (id I64 NOT NULL, team I64, active BOOL, name TEXT NOT NULL); CREATE TABLE teams (id I64 NOT NULL, title TEXT);", Limits::default()).unwrap();
    c
}
fn data(c: &HermeticCatalog) -> DataSet {
    let mut d = DataSet::new(c);
    d.set_rows(
        "people",
        &[
            vec![
                Value::I64(1),
                Value::I64(10),
                Value::Bool(true),
                Value::Text("O'Neil".into()),
            ],
            vec![
                Value::I64(2),
                Value::I64(20),
                Value::Bool(false),
                Value::Text("Béa".into()),
            ],
            vec![
                Value::I64(3),
                Value::Null,
                Value::Null,
                Value::Text("Carla".into()),
            ],
        ],
        Limits::default(),
    )
    .unwrap();
    d.set_rows(
        "teams",
        &[
            vec![Value::I64(10), Value::Text("X".into())],
            vec![Value::I64(30), Value::Null],
        ],
        Limits::default(),
    )
    .unwrap();
    d
}
fn run(trace: &mut Trace, sql: &str) {
    let c = catalog();
    let d = data(&c);
    let p = c.prepare(sql, &[], Limits::default()).unwrap();
    trace.push(p.execute(&c, &d, &BTreeMap::new()).unwrap().rows);
    trace.push(
        p.optimized()
            .execute(&c, &d, &BTreeMap::new())
            .unwrap()
            .rows,
    );
}
fn error(trace: &mut Trace, sql: &str) {
    trace.push(
        catalog()
            .prepare(sql, &[], Limits::default())
            .err()
            .map(|e| e.kind),
    );
}
observe!(real_where_aliases_literals_and_typed_bindings, trace, {
    let c = catalog();
    let d = data(&c);
    let p = c.prepare("SELECT p.id AS person, t.title AS team FROM people AS p LEFT JOIN teams t ON p.team = t.id WHERE p.id >= :minimum AND (p.active OR t.title IS NULL)",
        &[ParamDef { name:"minimum".into(),ty:ScalarType::I64,nullable:false }],Limits::default()).unwrap();
    let params = BTreeMap::from([("minimum".into(), Value::I64(2))]);
    trace.bytes(p.output()[0].name.as_bytes());
    trace.push(p.output()[0].nullable);
    trace.push(p.output()[1].nullable);
    trace.push(p.execute(&c, &d, &params).unwrap().rows);
    trace.push(p.optimized().execute(&c, &d, &params).unwrap().rows);
    trace.push(p.optimized().plan());
    trace.push(p.plan());
    trace.push(p.execute(&c, &d, &BTreeMap::new()).err().map(|e| e.kind));
    trace.push(
        p.execute(
            &c,
            &d,
            &BTreeMap::from([("minimum".into(), Value::Text("2".into()))]),
        )
        .err()
        .map(|e| e.kind),
    );
    run(
        &mut trace,
        "select id from people where name = 'O''Neil' or name = 'Béa'",
    );
});
observe!(outer_join_null_extension_and_filter_placement, trace, {
    run(
        &mut trace,
        "SELECT p.id AS person,t.id AS team FROM people p FULL OUTER JOIN teams t ON p.team = t.id",
    );
    run(
        &mut trace,
        "SELECT p.id AS person,t.id AS team FROM people p RIGHT JOIN teams t ON p.team=t.id",
    );
    run(
        &mut trace,
        "SELECT p.id FROM people p LEFT JOIN teams t ON p.team=t.id WHERE t.id IS NULL",
    );
    run(
        &mut trace,
        "SELECT p.id FROM people p LEFT JOIN teams t ON p.team=t.id WHERE t.id = 10",
    );
    let c = catalog();
    for join in ["INNER", "LEFT", "RIGHT", "FULL"] {
        let p = c
            .prepare(
                &format!(
                    "SELECT p.id AS p,t.id AS t FROM people p {join} JOIN teams t ON p.team=t.id"
                ),
                &[],
                Limits::default(),
            )
            .unwrap();
        trace.push(p.output()[0].nullable);
        trace.push(p.output()[1].nullable);
    }
    let p = c
        .prepare(
            "SELECT p.id FROM people p LEFT JOIN teams t ON p.team=t.id WHERE t.id IS NULL",
            &[],
            Limits::default(),
        )
        .unwrap()
        .optimized();
    trace.push(match p.plan() {
        RelPlan::Filter { input, .. } => match input.as_ref() {
            RelPlan::Join { kind, .. } => Some(kind),
            _ => None,
        },
        _ => None,
    });
});
observe!(
    self_joins_have_distinct_bound_identities_and_ast_dependencies,
    trace,
    {
        let c = catalog();
        let d = data(&c);
        let p = c.prepare("SELECT a.id AS first,b.id AS second FROM people a JOIN people b ON a.id=b.id WHERE a.id=2",&[],Limits::default()).unwrap();
        trace.push(p.columns()[0].binding);
        trace.push(p.columns()[4].binding);
        trace.push(match p.plan() {
            RelPlan::Filter { predicate, .. } => {
                Some(predicate.dependencies().into_iter().collect::<Vec<_>>())
            }
            _ => None,
        });
        trace.push(
            p.optimized()
                .execute(&c, &d, &BTreeMap::new())
                .unwrap()
                .rows,
        );
        error(
            &mut trace,
            "select id from people a join people b on a.id=b.id",
        );
        error(&mut trace, "select people.id from people p");
        error(
            &mut trace,
            "select a.id from people a join people a on a.id=a.id",
        );
        error(
            &mut trace,
            "select a.id,b.id from people a join people b on a.id=b.id",
        );
    }
);
observe!(sql_null_three_valued_logic_exhaustive, trace, {
    let mut c = HermeticCatalog::default();
    c.apply_ddl("CREATE TABLE truth (a BOOL,b BOOL)", Limits::default())
        .unwrap();
    let vals = [Some(false), Some(true), None];
    let mut rows = Vec::new();
    for a in vals {
        for b in vals {
            rows.push(vec![
                a.map_or(Value::Null, Value::Bool),
                b.map_or(Value::Null, Value::Bool),
            ]);
        }
    }
    let mut d = DataSet::new(&c);
    d.set_rows("truth", &rows, Limits::default()).unwrap();
    let p = c.prepare("SELECT a AND b AS conjunction,a OR b AS disjunction,NOT a AS negation,a=b AS equality,a IS NULL AS absent FROM truth",&[],Limits::default()).unwrap();
    let got = p.execute(&c, &d, &BTreeMap::new()).unwrap();
    trace.count(got.rows.len());
    for row in got.rows {
        trace.count(row.len());
        for value in row {
            trace.push(value);
        }
    }
    run(
        &mut trace,
        "SELECT id FROM people WHERE NOT active OR active IS NULL",
    );
    run(&mut trace, "SELECT id FROM people WHERE team=NULL");
});
observe!(
    outer_join_pushdown_differential_for_many_predicates_and_null_inputs,
    trace,
    {
        let mut c = HermeticCatalog::default();
        c.apply_ddl(
            "CREATE TABLE l (id I64); CREATE TABLE r (id I64)",
            Limits::default(),
        )
        .unwrap();
        let candidates = [Value::Null, Value::I64(0), Value::I64(1)];
        let predicates = [
            "a.id=0",
            "b.id=0",
            "a.id IS NULL",
            "b.id IS NULL",
            "a.id IS NOT NULL",
            "b.id IS NOT NULL",
            "a.id=0 AND b.id=0",
            "a.id=0 OR b.id IS NULL",
            "NOT (a.id=b.id)",
            "NULL OR a.id=0",
            "FALSE",
            "TRUE",
            "NULL",
            "(a.id=0 AND b.id=0) OR b.id IS NULL",
        ];
        // All 64 subsets of these small nullable inputs, for every join and predicate.
        for mask in 0..64 {
            let mut d = DataSet::new(&c);
            for (table, shift) in [("l", 0), ("r", 3)] {
                let rows: Vec<Vec<Value>> = candidates
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << (i + shift)) != 0)
                    .map(|(_, v)| vec![v.clone()])
                    .collect();
                d.set_rows(table, &rows, Limits::default()).unwrap();
            }
            for kind in ["INNER", "LEFT", "RIGHT", "FULL"] {
                for predicate in predicates {
                    let sql = format!(
                        "SELECT a.id AS a,b.id AS b FROM l a {kind} JOIN r b ON a.id=b.id WHERE {predicate}"
                    );
                    let p = c.prepare(&sql, &[], Limits::default()).unwrap();
                    let before = p.execute(&c, &d, &BTreeMap::new()).unwrap().rows;
                    let after = p
                        .optimized()
                        .execute(&c, &d, &BTreeMap::new())
                        .unwrap()
                        .rows;
                    trace.push(before);
                    trace.push(after);
                }
            }
        }
    }
);
observe!(
    ddl_atomic_deterministic_and_stale_revision_or_content_rejected,
    trace,
    {
        let mut c = catalog();
        let old = c.clone();
        trace.push(
            c.apply_ddl(
                "CREATE TABLE x (id I64); CREATE TABLE people (id I64)",
                Limits::default(),
            )
            .err()
            .map(|e| e.kind),
        );
        trace.push(&c);
        trace.push(&old);
        trace.push(
            c.apply_ddl("CREATE TABLE dup (x I64,X TEXT)", Limits::default())
                .err()
                .map(|e| e.kind),
        );
        trace.push(&c);
        trace.push(&old);
        let p = c
            .prepare("SELECT id FROM people", &[], Limits::default())
            .unwrap();
        let d = data(&c);
        c.apply_ddl(
            "DROP TABLE teams; CREATE TABLE teams (id I64 NOT NULL,title TEXT)",
            Limits::default(),
        )
        .unwrap();
        trace.push(p.execute(&c, &d, &BTreeMap::new()).err().map(|e| e.kind));
        let p2 = c
            .prepare("SELECT id FROM people", &[], Limits::default())
            .unwrap();
        trace.push(p2.execute(&c, &d, &BTreeMap::new()).err().map(|e| e.kind));
        let mut different = HermeticCatalog::default();
        different
            .apply_ddl(
                "CREATE TABLE people (id TEXT); CREATE TABLE teams (id I64)",
                Limits::default(),
            )
            .unwrap();
        trace.push(different.revision());
        trace.push(old.revision());
        trace.push(
            p.execute(&different, &d, &BTreeMap::new())
                .err()
                .map(|e| e.kind),
        );
        trace.push(old.tables().keys().map(String::as_str).collect::<Vec<_>>());
    }
);
observe!(unsupported_syntax_and_type_errors_are_explicit, trace, {
    for sql in [
        "select count(*) from people",
        "select id from people order by id",
        "select id from people;select id from teams",
        "select id from people -- hi",
        "select id from people where id+1=2",
        "select \"id\" from people",
        "select id from people cross join teams",
        "select id from people where id IN (1,2)",
        "select id from people where id=9223372036854775808",
    ] {
        error(&mut trace, sql);
    }
    error(&mut trace, "select NULL AS n from people");
    error(&mut trace, "select id from people where id='1'");
    error(&mut trace, "select id from people where id");
    error(&mut trace, "select id from people where :missing=1");
    error(&mut trace, "select id from people where active AND id");
    error(&mut trace, "select id from missing");
    error(&mut trace, "select missing from people");
    let defs = [ParamDef {
        name: "p".into(),
        ty: ScalarType::I64,
        nullable: false,
    }];
    trace.push(
        catalog()
            .prepare("SELECT id FROM people", &defs, Limits::default())
            .err()
            .map(|e| e.kind),
    );
    trace.push(
        catalog()
            .prepare(
                "SELECT id FROM people WHERE id=:p",
                &[defs[0].clone(), defs[0].clone()],
                Limits::default(),
            )
            .err()
            .map(|e| e.kind),
    );
});
observe!(data_rejection_is_atomic_and_empty_inputs_explicit, trace, {
    let c = catalog();
    let mut d = data(&c);
    let old = d.tables().clone();
    for invalid in [
        vec![vec![Value::I64(4)]],
        vec![vec![
            Value::Null,
            Value::Null,
            Value::Null,
            Value::Text("x".into()),
        ]],
        vec![vec![
            Value::Text("wrong".into()),
            Value::Null,
            Value::Null,
            Value::Text("x".into()),
        ]],
    ] {
        trace.push(
            d.set_rows("people", &invalid, Limits::default())
                .err()
                .map(|e| e.kind),
        );
        trace.push(d.tables());
        trace.push(&old);
    }
    let p = c
        .prepare("select id from people", &[], Limits::default())
        .unwrap();
    trace.push(
        p.execute(&c, &DataSet::new(&c), &BTreeMap::new())
            .err()
            .map(|e| e.kind),
    );
    d.set_rows("people", &[], Limits::default()).unwrap();
    trace.push(p.execute(&c, &d, &BTreeMap::new()).unwrap().rows.is_empty());
});
observe!(all_scalar_types_and_finite_float_policy, trace, {
    let mut c = HermeticCatalog::default();
    c.apply_ddl(
        "CREATE TABLE scalars (u U64 NOT NULL,f F64 NOT NULL,b BYTES NOT NULL)",
        Limits::default(),
    )
    .unwrap();
    let mut d = DataSet::new(&c);
    trace.push(
        d.set_rows(
            "scalars",
            &[vec![
                Value::U64(u64::MAX),
                Value::F64(f64::NAN),
                Value::Bytes(vec![]),
            ]],
            Limits::default(),
        )
        .err()
        .map(|e| e.kind),
    );
    d.set_rows(
        "scalars",
        &[vec![
            Value::U64(u64::MAX),
            Value::F64(-0.0),
            Value::Bytes(vec![0, 255]),
        ]],
        Limits::default(),
    )
    .unwrap();
    let defs = [
        ParamDef {
            name: "u".into(),
            ty: ScalarType::U64,
            nullable: false,
        },
        ParamDef {
            name: "f".into(),
            ty: ScalarType::F64,
            nullable: false,
        },
        ParamDef {
            name: "b".into(),
            ty: ScalarType::Bytes,
            nullable: true,
        },
    ];
    let p = c
        .prepare(
            "SELECT u,f,b FROM scalars WHERE u=:u AND f=:f AND b=:b",
            &defs,
            Limits::default(),
        )
        .unwrap();
    let mut params = BTreeMap::from([
        ("u".into(), Value::U64(u64::MAX)),
        ("f".into(), Value::F64(0.0)),
        ("b".into(), Value::Bytes(vec![0, 255])),
    ]);
    trace.push(p.execute(&c, &d, &params).unwrap().rows.len());
    params.insert("b".into(), Value::Null);
    trace.push(p.execute(&c, &d, &params).unwrap().rows.is_empty());
    params.insert("f".into(), Value::F64(f64::INFINITY));
    trace.push(p.execute(&c, &d, &params).err().map(|e| e.kind));
});
observe!(limits_fail_closed_at_parse_catalog_and_execution, trace, {
    let c = catalog();
    let d = data(&c);
    let sql = "SELECT id FROM people";
    for limits in [
        Limits {
            sql_bytes: sql.len() - 1,
            ..Limits::default()
        },
        Limits {
            tokens: 3,
            ..Limits::default()
        },
        Limits {
            nodes: 0,
            ..Limits::default()
        },
        Limits {
            relations: 0,
            ..Limits::default()
        },
        Limits {
            tables: 1,
            ..Limits::default()
        },
        Limits {
            columns_per_table: 1,
            ..Limits::default()
        },
        Limits {
            work: usize::MAX,
            ..Limits::default()
        },
    ] {
        trace.push(c.prepare(sql, &[], limits).err().map(|e| e.kind));
    }
    trace.push(
        c.prepare(
            "SELECT id FROM people WHERE (((id=1)))",
            &[],
            Limits {
                nesting: 2,
                ..Limits::default()
            },
        )
        .err()
        .map(|e| e.kind),
    );
    for limits in [
        Limits {
            input_rows: 2,
            ..Limits::default()
        },
        Limits {
            input_bytes: 1,
            ..Limits::default()
        },
        Limits {
            work: 2,
            ..Limits::default()
        },
        Limits {
            intermediate_rows: 1,
            ..Limits::default()
        },
        Limits {
            intermediate_bytes: 1,
            ..Limits::default()
        },
        Limits {
            output_rows: 1,
            ..Limits::default()
        },
        Limits {
            output_bytes: 1,
            ..Limits::default()
        },
    ] {
        let p = c.prepare(sql, &[], limits).unwrap();
        trace.push(p.execute(&c, &d, &BTreeMap::new()).err().map(|e| e.kind));
    }
    let mut c2 = HermeticCatalog::default();
    let old = c2.clone();
    trace.push(
        c2.apply_ddl(
            "CREATE TABLE x(id I64);CREATE TABLE y(id I64)",
            Limits {
                tables: 1,
                ..Limits::default()
            },
        )
        .err()
        .map(|e| e.kind),
    );
    trace.push(&c2);
    trace.push(old);
    trace.push(
        c2.apply_ddl(
            "CREATE TABLE x(id I64,a BOOL)",
            Limits {
                columns_per_table: 1,
                ..Limits::default()
            },
        )
        .err()
        .map(|e| e.kind),
    );
});

observe!(nested_outer_joins_preserve_prior_nullable_columns, trace, {
    let mut c = catalog();
    c.apply_ddl(
        "CREATE TABLE labels (id I64 NOT NULL,label TEXT NOT NULL)",
        Limits::default(),
    )
    .unwrap();
    let mut d = data(&c);
    d.set_rows(
        "labels",
        &[
            vec![Value::I64(30), Value::Text("thirty".into())],
            vec![Value::I64(40), Value::Text("forty".into())],
        ],
        Limits::default(),
    )
    .unwrap();
    let p=c.prepare("SELECT p.id AS person,t.id AS team,x.label FROM people p LEFT JOIN teams t ON p.team=t.id FULL JOIN labels x ON t.id=x.id WHERE p.id IS NULL OR p.id>=2",&[],Limits::default()).unwrap();
    trace.count(p.output().len());
    for col in p.output() {
        trace.push(col.nullable);
    }
    trace.push(p.execute(&c, &d, &BTreeMap::new()).unwrap().rows);
    trace.push(
        p.optimized()
            .execute(&c, &d, &BTreeMap::new())
            .unwrap()
            .rows,
    );
    let query=c.prepare("SELECT p.id FROM people p LEFT JOIN teams t ON p.team=t.id LEFT JOIN labels x ON t.id=x.id WHERE p.id>=2 AND x.label IS NULL",&[],Limits::default()).unwrap();
    trace.push(query.execute(&c, &d, &BTreeMap::new()).unwrap().rows);
    trace.push(
        query
            .optimized()
            .execute(&c, &d, &BTreeMap::new())
            .unwrap()
            .rows,
    );
});
observe!(
    joined_duplicates_are_bag_rows_and_null_never_equals_null,
    trace,
    {
        let mut c = HermeticCatalog::default();
        c.apply_ddl(
            "CREATE TABLE a (x I64);CREATE TABLE b (x I64)",
            Limits::default(),
        )
        .unwrap();
        let mut d = DataSet::new(&c);
        d.set_rows(
            "a",
            &[vec![Value::I64(1)], vec![Value::I64(1)], vec![Value::Null]],
            Limits::default(),
        )
        .unwrap();
        d.set_rows(
            "b",
            &[vec![Value::I64(1)], vec![Value::I64(1)], vec![Value::Null]],
            Limits::default(),
        )
        .unwrap();
        let p = c
            .prepare(
                "SELECT a.x AS a,b.x AS b FROM a FULL JOIN b ON a.x=b.x",
                &[],
                Limits::default(),
            )
            .unwrap();
        let rows = p.execute(&c, &d, &BTreeMap::new()).unwrap().rows;
        trace.count(rows.len());
        for row in rows {
            trace.push(&row[0]);
            trace.push(&row[1]);
        }
    }
);
observe!(
    cartesian_work_is_bounded_even_when_on_matches_nothing,
    trace,
    {
        let mut c = HermeticCatalog::default();
        c.apply_ddl(
            "CREATE TABLE a (x I64);CREATE TABLE b (x I64)",
            Limits::default(),
        )
        .unwrap();
        let mut d = DataSet::new(&c);
        for name in ["a", "b"] {
            d.set_rows(
                name,
                &(0..50).map(|x| vec![Value::I64(x)]).collect::<Vec<_>>(),
                Limits::default(),
            )
            .unwrap();
        }
        let p = c
            .prepare(
                "SELECT a.x FROM a JOIN b ON FALSE",
                &[],
                Limits {
                    work: 10_000,
                    ..Limits::default()
                },
            )
            .unwrap();
        trace.push(p.execute(&c, &d, &BTreeMap::new()).err().map(|e| e.kind));
    }
);

observe!(
    star_projection_bind_nullability_and_exact_sql_boundaries,
    trace,
    {
        let c = catalog();
        let d = data(&c);
        let sql = "SELECT * FROM people";
        let p = c
            .prepare(
                sql,
                &[],
                Limits {
                    sql_bytes: sql.len(),
                    tokens: 4,
                    ..Limits::default()
                },
            )
            .unwrap();
        trace.push(
            p.output()
                .iter()
                .map(|c| c.name.as_str())
                .collect::<Vec<_>>(),
        );
        trace.push(p.execute(&c, &d, &BTreeMap::new()).unwrap().rows);
        trace.push(&d.tables()["people"]);
        let p = c
            .prepare(
                "SELECT :p AS value FROM people WHERE id=1",
                &[ParamDef {
                    name: "p".into(),
                    ty: ScalarType::Text,
                    nullable: true,
                }],
                Limits::default(),
            )
            .unwrap();
        trace.push(p.output()[0].nullable);
        trace.push(
            p.execute(&c, &d, &BTreeMap::from([("p".into(), Value::Null)]))
                .unwrap()
                .rows,
        );
        trace.push(
            p.execute(
                &c,
                &d,
                &BTreeMap::from([("p".into(), Value::Null), ("extra".into(), Value::I64(0))]),
            )
            .err()
            .map(|e| e.kind),
        );
    }
);

observe!(
    malformed_and_excessive_inputs_fail_without_partial_catalog_changes,
    trace,
    {
        let malformed = [
            "CREATE TABLE empty ()",
            "CREATE TABLE a (x I64 NOT NULL NULL)",
            "CREATE TABLE a (x I64 PRIMARY KEY)",
            "CREATE TABLE a (x VARCHAR(20))",
            "DROP TABLE absent",
            "CREATE TABLE a (x TEXT DEFAULT 'x')",
        ];
        for sql in malformed {
            let mut c = catalog();
            let before = c.clone();
            trace.push(c.apply_ddl(sql, Limits::default()).is_err());
            trace.push(c);
            trace.push(before);
        }
        for sql in [
            "SELECT name FROM people WHERE name='unterminated",
            "SELECT id FROM people WHERE : =1",
            "SELECT id FROM people WHERE id=--1",
            "SELECT id FROM people WHERE id=1 != 2",
            "SELECT id FROM people WHERE (((id=1)",
            "SELECT id FROM people WHERE NOT",
            "SELECT id FROM people WHERE name='日本語' trailing",
        ] {
            error(&mut trace, sql);
        }
        let c = catalog();
        let mut d = data(&c);
        let before = d.tables().clone();
        trace.push(
            d.set_rows(
                "people",
                &vec![vec![]; 11],
                Limits {
                    input_rows: 10,
                    ..Limits::default()
                },
            )
            .err()
            .map(|e| e.kind),
        );
        trace.push(d.tables());
        trace.push(&before);
        trace.push(
            d.set_rows(
                "people",
                &[vec![
                    Value::I64(1),
                    Value::Null,
                    Value::Null,
                    Value::Text("large".repeat(100)),
                ]],
                Limits {
                    input_bytes: 8,
                    ..Limits::default()
                },
            )
            .err()
            .map(|e| e.kind),
        );
        trace.push(d.tables());
        trace.push(&before);
        let sql = format!("SELECT id FROM people WHERE {}TRUE", "NOT ".repeat(33));
        trace.push(
            c.prepare(&sql, &[], Limits::default())
                .err()
                .map(|e| e.kind),
        );
        let sql = format!(
            "SELECT id FROM people WHERE {}",
            vec!["TRUE"; 260].join(" OR ")
        );
        trace.push(
            c.prepare(&sql, &[], Limits::default())
                .err()
                .map(|e| e.kind),
        );
    }
);

observe!(
    rejected_row_updates_preserve_borrowed_inputs_for_recovery,
    trace,
    {
        let c = catalog();
        let mut d = data(&c);
        let stored = d.tables().clone();
        let valid = vec![vec![
            Value::I64(4),
            Value::Null,
            Value::Null,
            Value::Text("recover me".into()),
        ]];
        let invalid = vec![vec![
            Value::Text("wrong type".into()),
            Value::Null,
            Value::Null,
            Value::Text("keep me".into()),
        ]];
        for (table, rows, limits) in [
            ("people", &invalid, Limits::default()),
            ("missing", &valid, Limits::default()),
            ("bad name", &valid, Limits::default()),
            (
                "people",
                &valid,
                Limits {
                    work: usize::MAX,
                    ..Limits::default()
                },
            ),
            (
                "people",
                &valid,
                Limits {
                    input_rows: 0,
                    ..Limits::default()
                },
            ),
            (
                "people",
                &valid,
                Limits {
                    input_bytes: 0,
                    ..Limits::default()
                },
            ),
        ] {
            let before = rows.clone();
            trace.push(d.set_rows(table, rows, limits).err().map(|e| e.kind));
            trace.push(rows);
            trace.push(&before);
            trace.push(d.tables());
            trace.push(&stored);
        }
        // The same retained owner can be corrected/retried after a failed update.
        d.set_rows("people", &valid, Limits::default()).unwrap();
        trace.push(&d.tables()["people"]);
        trace.push(&valid);
        trace.push(&valid[0][3]);
    }
);
