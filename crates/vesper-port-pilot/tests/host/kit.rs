//! Exercise ownership, callbacks, failures and the generated Rust handles.
mod verdict;
use verdict::observe;
use vesper_port_pilot::kit::patterns::*;
use vesper_port_pilot::kit::*;

struct Fixed(u64);
impl Clock for Fixed {
    fn now(&self) -> u64 {
        self.0
    }
}

#[derive(Default)]
struct Log(Vec<String>);
impl Transport for Log {
    fn send(&mut self, to: u32, bytes: u64) {
        self.0.push(format!("send {to} {bytes}"));
    }
    fn wait(&mut self, ticks: u64) {
        self.0.push(format!("wait {ticks}"));
    }
}

observe!(sequence_results, trace, {
    trace.push(squares(0));
    trace.push(squares(5));
    trace.push(squares(1000).len());
    trace.push(digits(0));
    trace.push(digits(9071));
    trace.push(digits(u64::MAX).len());
    trace.push(countdown(3));
    trace.push(countdown(-1));
    let mut xs = vec![7];
    push_squares(&mut xs, 4);
    trace.push(&xs);
    push_squares(&mut xs, 0);
    trace.push(xs.len());
    let mut grown = Vec::new();
    push_squares(&mut grown, 300);
    trace.push(grown[299]);
    let mut x = u64::MAX;
    bump(&mut x, 2);
    trace.push(x);
});

observe!(slice_parameters, trace, {
    trace.push(sum(&[]));
    trace.push(sum(&[1, 2, 3, u64::MAX]));
    trace.push(count_digits(b"a1b22c333:"));
    trace.push(count_digits(b""));
    let mut xs = [1, -2, 3, i32::MAX];
    scale(&mut xs, -3);
    trace.push(xs);
    let mut empty: [i32; 0] = [];
    scale(&mut empty, 5);
    trace.push(empty);
});

observe!(strings, trace, {
    trace.push(greet("Ada"));
    trace.push(greet(""));
    trace.push(greet("wörld ✓"));
    trace.push(word_count("  the quick  brown fox"));
    trace.push(word_count(""));
    let mut s = String::from("hey");
    shout(&mut s);
    shout(&mut s);
    trace.push(s);
    let mut empty = String::new();
    shout(&mut empty);
    trace.push(empty);
    let mut long = "x".repeat(1000);
    shout(&mut long);
    trace.push(long.len());
    let mut note = Note::new("draft");
    trace.push(note_text(&note));
    note.append(", then more");
    note.append(" — and ünïcode");
    trace.push(note_text(&note));
    trace.push(note.edits());
    note.clear();
    trace.push(note_text(&note));
    trace.push(note.edits());
    let mut kept = note_adopt(String::from("kept past the call"));
    trace.push(note_text(&kept));
    kept.append("!");
    trace.push(note_text(&kept));
    trace.push(note_text(&note_adopt(String::new())));
    let note = std::thread::spawn(move || {
        note.append("moved");
        note
    })
    .join()
    .unwrap();
    trace.push(note_text(&note));
});

observe!(owned_handles, trace, {
    let mut c = Counter::new();
    trace.push(c.total());
    c.record(5);
    c.record(7);
    trace.push(c.total());
    trace.push(c.hits());
    c.reset();
    trace.push(c.total());
    trace.push(c.hits());
    for v in 0..100 {
        c.record(v);
    }
    trace.push(c.total());
    trace.push(c.hits().len());
    trace.push(std::thread::spawn(move || c.total()).join().unwrap());
});

observe!(linear_handles, trace, {
    trace.push(Ticket::open(41).close());
    let tickets: Vec<_> = (0..10).map(Ticket::open).collect();
    trace.push(tickets.into_iter().map(Ticket::close).collect::<Vec<_>>());
});

observe!(recursive_enum_handles, trace, {
    trace.push(tree_shape(&Tree::build(0)));
    trace.push(tree_shape(&Tree::build(1)));
    trace.push(Tree::build(1).sum());
    trace.push(Tree::build(3).sum());
    let big = Tree::build(10);
    let shape = tree_shape(&big);
    drop(big);
    let mut leaves = 0;
    let mut stack = vec![&shape];
    while let Some(n) = stack.pop() {
        match n {
            TreeNode::Leaf(_) => leaves += 1,
            TreeNode::Node(l, r) => stack.extend([&**l, &**r]),
        }
    }
    trace.push(leaves);
});

observe!(generic_instances, trace, {
    trace.push(largest_u64(&[], 3));
    trace.push(largest_u64(&[4, 9, 2], 3));
    trace.push(largest_u64(&[u64::MAX, 1], 0));
    trace.push(largest_i64(&[-4, -9, -2], i64::MIN));
    trace.push(largest_i64(&[-4], 0));
});

observe!(vsys_imports, trace, {
    trace.push(shim::TICKS);
    trace.push(stamp(5));
    trace.push(stamp(u64::MAX));
});

observe!(pattern_token_slab, trace, {
    let mut slab = TokenSlab::new();
    slab.push(String::from("a"));
    slab.push(String::from("b"));
    trace.push(slab.pop());
    slab.push(String::from("c"));
    trace.push(slab.pop());
    trace.push(slab.pop());
    trace.push(slab.pop());
    for i in 0..1000 {
        slab.push(i.to_string());
    }
    trace.push((0..1000).filter_map(|_| slab.pop()).count());
});

observe!(pattern_sink_closure, trace, {
    let mut words = Vec::new();
    for_each_word(b"  the quick  brown fox", |w| {
        words.push(String::from_utf8(w.to_vec()).unwrap())
    });
    trace.push(words);
    let mut n = 0;
    for_each_word(b"   ", |_| n += 1);
    trace.push(n);
});

observe!(pattern_trait_as_value_and_plan, trace, {
    trace.push(is_expired(&Fixed(10), 10));
    trace.push(is_expired(&Fixed(9), 10));
    let mut log = Log::default();
    broadcast(&mut log, 2, 64, 5);
    trace.push(log.0);
    trace.push(plan_sends(1, 8, 2));
});

observe!(pattern_errors_through_fail, trace, {
    trace.push(mean(&[2, 4, 9]));
    trace.push(mean(&[]));
    trace.push(mean(&[999_999, 2]));
    trace.push(mean_or_zero(&[]));
    let error: Box<dyn std::error::Error> = Box::new(mean(&[]).unwrap_err());
    trace.push(error.to_string());
});

#[cfg(feature = "vesper-port")]
observe!(borrowed_views_read_in_place, trace, {
    let mut c = Counter::new();
    c.record(3);
    c.record(4);
    let view = c.as_ref();
    trace.push(view.total());
    trace.push(view.hits().to_vec());
    trace.push(view.hits().get(1));
    trace.push(view.hits().get(2));
    let t = Tree::build(1);
    let left = match t.as_ref().view() {
        TreeView::Node(l, _) => match l.view() {
            TreeView::Leaf(n) => Some(n),
            _ => None,
        },
        _ => None,
    };
    trace.push(left);
    trace.push(Ticket::open(9).as_ref().id());
});
