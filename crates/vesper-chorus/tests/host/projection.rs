//! Parsing, well-formedness, endpoint projection and mergeability.

pub mod verdict;
use verdict::observe;
use vesper_chorus::check::{ExploreError, ExploreLimits, explore, explore_locals};

use vesper_chorus::{
    LocalType, ProjectionError, RoleId, are_dual, parse_choreography, project, project_all,
};

const TWO_BUYER: &str = "
roles B1, B2, S;
B1 -> S: Title(String);
S -> B1: Quote(u64);
S -> B2: Quote(u64);
B1 -> B2: Share(u64);
B2 -> S {
    Ok() {
        B2 -> S: Address(String);
        S -> B2: Date(u64);
    }
    Quit() { }
}
";

fn render(src: &str, role: &str) -> String {
    let c = parse_choreography(src).unwrap();
    project(&c, role).unwrap().render(&c)
}

observe!(two_buyer_projects_to_the_textbook_local_types, facts, {
    facts.bytes(render(TWO_BUYER, "B1").as_bytes());
    facts.bytes(render(TWO_BUYER, "B2").as_bytes());
    facts.bytes(render(TWO_BUYER, "S").as_bytes());
    let c = parse_choreography(TWO_BUYER).unwrap();
    let r = explore(&c, ExploreLimits::default()).unwrap();
    facts.count(r.completed);
    facts.flag(r.queue_bound_hit);
});

observe!(
    unmergeable_third_party_branch_is_rejected_with_a_precise_reason,
    facts,
    {
        // C is never told which branch A chose, but must send in one and not the
        // other.
        let src = "
roles A, B, C;
A -> B {
    Left() { C -> B: Ping(); }
    Right() { }
}
";
        let c = parse_choreography(src).unwrap();
        // A and B project fine.
        project(&c, "A").unwrap();
        project(&c, "B").unwrap();
        let err = project(&c, "C").unwrap_err();
        facts.push(&err);
        if let ProjectionError::Unmergeable(u) = &err {
            facts.push((u.role.as_str(), u.decider.as_str(), u.notified.as_str()));
            facts.push((u.left_label.as_str(), u.right_label.as_str()));
            facts.bytes(u.left.as_bytes());
            facts.bytes(u.right.as_bytes());
            facts.flag(u.path.is_empty());
        }
        facts.bytes(err.to_string().as_bytes());
        facts.push(explore(&c, ExploreLimits::default()));
    }
);

observe!(informed_third_party_merges_into_an_offer, facts, {
    // C learns the choice from B, by label, in both branches.
    let src = "
roles A, B, C;
A -> B {
    Left() { B -> C: GoLeft(); C -> A: Done(); }
    Right() { B -> C: GoRight(u64); C -> A: Done(); }
}
";
    facts.bytes(render(src, "C").as_bytes());
    // A must not merge: it chose. It selects.
    facts.bytes(render(src, "A").as_bytes());
    let c = parse_choreography(src).unwrap();
    facts.count(explore(&c, ExploreLimits::default()).unwrap().completed);
});

observe!(
    identical_third_party_behaviour_needs_no_notification,
    facts,
    {
        let src = "
roles A, B, C;
A -> B {
    Left() { C -> B: Log(); }
    Right() { C -> B: Log(); B -> A: Ack(); }
}
";
        facts.bytes(render(src, "C").as_bytes());
        let c = parse_choreography(src).unwrap();
        explore(&c, ExploreLimits::default()).unwrap();
    }
);

observe!(nested_choice_path_is_reported, facts, {
    let src = "
roles A, B, C, D;
A -> B: Start();
A -> B {
    One() {
        B -> C {
            X() { D -> A: Late(); }
            Y() { }
        }
    }
    Two() { B -> C: Z(); }
}
";
    let c = parse_choreography(src).unwrap();
    let err = project(&c, "D").unwrap_err();
    facts.push(&err);
    if let ProjectionError::Unmergeable(u) = err {
        facts.bytes(u.decider.as_bytes());
        facts.push(u.path);
        facts.bytes(u.left_label.as_bytes());
    }
});

observe!(payload_mismatch_on_a_merged_label_is_rejected, facts, {
    let src = "
roles A, B, C;
A -> B {
    L() { B -> C: Data(u64); }
    R() { B -> C: Data(String); }
}
";
    let c = parse_choreography(src).unwrap();
    let failure = project(&c, "C").unwrap_err();
    facts.push(&failure);
    if let ProjectionError::PayloadMismatch(p) = failure {
        facts.bytes(p.label.as_bytes());
    }
});

const STREAM: &str = "
roles P, C, L;
rec Loop {
    P -> C {
        More(u64) { C -> L: Seen(u64); continue Loop; }
        Stop() { C -> L: Closed(); }
    }
}
";

observe!(recursion_projects_and_runs, facts, {
    facts.bytes(render(STREAM, "P").as_bytes());
    facts.bytes(render(STREAM, "L").as_bytes());
    let c = parse_choreography(STREAM).unwrap();
    let r = explore(&c, ExploreLimits::default()).unwrap();
    facts.count(r.completed);
    // The producer can run ahead of the consumer: the explorer bounds the
    // queues and says so.
    facts.flag(r.queue_bound_hit);
});

observe!(uninformed_role_after_a_loop_is_unmergeable, facts, {
    // L never learns when the loop ends.
    let src = "
roles P, C, L;
rec X {
    P -> C {
        More() { continue X; }
        Stop() { C -> L: Done(); }
    }
}
";
    let c = parse_choreography(src).unwrap();
    let err = project(&c, "L").unwrap_err();
    let failure = err;
    facts.push(&failure);
    if let ProjectionError::Unmergeable(u) = failure {
        facts.bytes(u.left.as_bytes());
        facts.bytes(u.right.as_bytes());
    }
});

observe!(role_outside_a_loop_projects_through_it, facts, {
    let src = "
roles A, B, C;
A -> C: Hello();
rec X {
    A -> B {
        Again() { continue X; }
        Stop() { }
    }
}
";
    facts.bytes(render(src, "C").as_bytes());
    let c = parse_choreography(src).unwrap();
    explore(&c, ExploreLimits::default()).unwrap();
});

observe!(sequencing_after_a_choice_continues_every_branch, facts, {
    let src = "
roles A, B;
A -> B { L() { } R() { B -> A: Extra(); } }
A -> B: After();
";
    facts.bytes(render(src, "A").as_bytes());
    // `end` stops a branch before the continuation.
    let src = "
roles A, B;
A -> B { L() { end; } R() { } }
A -> B: After();
";
    facts.bytes(render(src, "B").as_bytes());
});

observe!(local_actions_project_only_to_their_role, facts, {
    let src = "
roles L, F;
L -> F: Append(Batch);
F: persist;
F -> L: Ack();
";
    facts.bytes(render(src, "F").as_bytes());
    facts.bytes(render(src, "L").as_bytes());
    // A local action in only one branch of an uninformed role is a
    // behavioural difference.
    let src = "
roles A, B, C;
A -> B { L() { C: log; B -> C: X(); } R() { B -> C: Y(); } }
";
    let c = parse_choreography(src).unwrap();
    let failure = project(&c, "C").unwrap_err();
    facts.push(&failure);
    if let ProjectionError::Unmergeable(u) = failure {
        facts.bytes(u.left.as_bytes());
    }
});

observe!(binary_projections_are_dual, facts, {
    let src = "
roles C, S;
rec X {
    C -> S {
        Req(u64) { S -> C: Resp(u64); continue X; }
        Bye() { }
    }
}
";
    let c = parse_choreography(src).unwrap();
    let all = project_all(&c).unwrap();
    facts.flag(are_dual(RoleId(0), &all[0], RoleId(1), &all[1]));
    // Breaking one side breaks duality.
    let broken = LocalType::Send {
        peer: RoleId(1),
        label: "Req".into(),
        payload: "u64".into(),
        next: Box::new(LocalType::End),
    };
    facts.flag(are_dual(RoleId(0), &broken, RoleId(1), &all[1]));
});

observe!(
    hand_written_endpoints_that_skip_projection_can_deadlock,
    facts,
    {
        let c = parse_choreography("roles A, B; A -> B: X(); B -> A: Y();").unwrap();
        // Both wait for the other first.
        let a = LocalType::Recv {
            peer: RoleId(1),
            label: "Y".into(),
            payload: String::new(),
            next: Box::new(LocalType::End),
        };
        let b = LocalType::Recv {
            peer: RoleId(0),
            label: "X".into(),
            payload: String::new(),
            next: Box::new(LocalType::End),
        };
        let result = explore_locals(&c, vec![a, b], ExploreLimits::default());
        facts.push(&result);
        if let Err(ExploreError::Deadlock { waiting }) = result {
            facts.count(waiting.len());
        }
        // A receiver that does not expect a label sees it at its queue head.
        let a = LocalType::Send {
            peer: RoleId(1),
            label: "Z".into(),
            payload: String::new(),
            next: Box::new(LocalType::End),
        };
        let b = LocalType::Recv {
            peer: RoleId(0),
            label: "X".into(),
            payload: String::new(),
            next: Box::new(LocalType::End),
        };
        facts.push(explore_locals(
            &c,
            vec![a.clone(), b],
            ExploreLimits::default(),
        ));
        // A message nobody receives is an orphan.
        facts.push(explore_locals(
            &c,
            vec![a, LocalType::End],
            ExploreLimits::default(),
        ));
    }
);

observe!(well_formedness_errors_are_typed, facts, {
    let wf = |src: &str| parse_choreography(src).unwrap_err().kind;
    facts.push(wf("roles A, B; A -> A: X();"));
    facts.push(wf("roles A, B; A -> B { L() {} L() {} }"));
    facts.push(wf("roles A, B; A -> B: X(); continue Y;"));
    facts.push(wf("roles A, B; rec X { A: spin; continue X; }"));
    facts.push(wf(
        "roles A, B; rec X { A -> B: M(); rec X { continue X; } }",
    ));
    facts.push(wf("roles A, B, C; A -> B: X();"));
    facts.push(wf("roles A, A; A -> A: X();"));
});

observe!(parse_errors_carry_positions, facts, {
    let e = parse_choreography("roles A, B;\nA -> Q: X();").unwrap_err();
    facts.push((e.line, e.col));
    facts.push(e.kind);
    let e = parse_choreography("roles A, B; A -> B: X(); end; A -> B: Y();").unwrap_err();
    facts.push(e.kind);
    let e = parse_choreography("roles A, B; A -> B X();").unwrap_err();
    facts.push(e.kind);
    let e = parse_choreography("roles A, B; A -> B: X(").unwrap_err();
    facts.push(e.kind);
    let e = parse_choreography("roles A; A $").unwrap_err();
    facts.push(e.kind);
    // Generic payload types are kept verbatim.
    let c = parse_choreography("roles A, B; A -> B: Batch(Vec[Pair[u64, core::Entry]]);").unwrap();
    facts.bytes(project(&c, "B").unwrap().render(&c).as_bytes());
});

observe!(hostile_inputs_are_bounded, facts, {
    // Exponential blow-up through sequencing after nested choices.
    let mut src = String::from("roles A, B;\n");
    for _ in 0..40 {
        src.push_str("A -> B { L() { } R() { } }\n");
    }
    let e = parse_choreography(&src).unwrap_err();
    facts.push(e.kind);
    // Deep nesting.
    let mut src = String::from("roles A, B;\n");
    for _ in 0..2000 {
        src.push_str("A -> B { L() {");
    }
    let e = parse_choreography(&src).unwrap_err();
    facts.push(e.kind);
    // Oversized source.
    let big = "x".repeat(vesper_chorus::parse::MAX_SOURCE_BYTES + 1);
    facts.push(parse_choreography(&big).unwrap_err().kind);
    // Garbage never panics.
    let mut seed = 0x1234_5678u64;
    let alphabet = b"AB->:;{}()[], recontinuendroles\n/";
    for _ in 0..2000 {
        let mut s = String::from("roles A, B; ");
        for _ in 0..(seed % 60) {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            s.push(alphabet[(seed >> 33) as usize % alphabet.len()] as char);
        }
        if let Ok(c) = parse_choreography(&s) {
            for r in ["A", "B"] {
                let _ = project(&c, r);
            }
        }
    }
});

observe!(long_sequential_protocols_are_supported, facts, {
    let mut src = String::from("roles A, B;\n");
    for i in 0..250 {
        if i % 2 == 0 {
            src.push_str("A -> B: Ping(u64);\n");
        } else {
            src.push_str("B -> A: Pong(u64);\n");
        }
    }
    let c = parse_choreography(&src).unwrap();
    let all = project_all(&c).unwrap();
    facts.flag(are_dual(RoleId(0), &all[0], RoleId(1), &all[1]));
    // Beyond the depth limit the parser refuses instead of building a tree
    // that recursive passes could not handle.
    for _ in 0..10 {
        src.push_str("A -> B: Ping(u64);\n");
    }
    facts.push(parse_choreography(&src).unwrap_err().kind);
});

observe!(
    absent_role_in_an_inner_loop_that_exits_to_an_outer_loop_must_merge,
    facts,
    {
        // C sits out the inner loop, but the inner loop can jump back to the
        // outer one, where C must act again: C cannot simply end.
        let src = "
roles A, B, C;
rec Outer {
    C -> A: Tick();
    rec Inner {
        A -> B {
            Again() { continue Inner; }
            Back() { continue Outer; }
        }
    }
}
";
        let c = parse_choreography(src).unwrap();
        let failure = project(&c, "C").unwrap_err();
        facts.push(&failure);
        if let ProjectionError::Unmergeable(u) = failure {
            facts.bytes(u.left.as_bytes());
            facts.bytes(u.right.as_bytes());
        }
    }
);

observe!(recursion_variables_are_lexically_scoped, facts, {
    // `continue X` after the loop's closing brace is out of scope, even
    // though the statement is placed inside the loop as its exit path.
    let e = parse_choreography("roles A, B; rec X { A -> B: Ping(); } continue X;").unwrap_err();
    facts.push(e.kind);
    // Two sequential loops may reuse a name.
    let src = "
roles A, B;
rec X { A -> B { More() { continue X; } Done() { } } }
rec X { B -> A { More() { continue X; } Done() { } } }
";
    let c = parse_choreography(src).unwrap();
    let a = project(&c, "A").unwrap().render(&c);
    facts.bytes(a.as_bytes());
    explore(&c, ExploreLimits::default()).unwrap();
    // Lexical shadowing is still an error.
    let e =
        parse_choreography("roles A, B; rec X { A -> B: M(); rec X { continue X; } }").unwrap_err();
    facts.push(e.kind);
});

observe!(loops_merge_up_to_binder_names, facts, {
    let src = "
roles A, B, C, D;
A -> B {
    L() { rec X { C -> D { Ping() { continue X; } Stop() { } } } }
    R() { rec Y { C -> D { Ping() { continue Y; } Stop() { } } } }
}
";
    let c = parse_choreography(src).unwrap();
    facts.bytes(project(&c, "C").unwrap().render(&c).as_bytes());
    explore(&c, ExploreLimits::default()).unwrap();
});
