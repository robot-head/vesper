//! The byte adapter the Stage 1 runner appends to the frontend (#6898).
use vesper_codegen_verified::stage1_measure::source_module;

#[test]
fn an_empty_input_has_no_leaves_and_reads_minus_one() {
    let text = source_module(&[]);
    assert!(text.contains("fn source_len() -> i64 { 0 }"));
    assert!(!text.contains("source_leaf_0"));
    assert!(text.contains("{ -1 }"));
}

#[test]
fn leaves_hold_sixty_four_bytes_and_zero_pad() {
    let text = source_module(b"ab");
    assert!(text.contains("fn source_leaf_0(i: i64) -> i64"));
    assert!(text.contains("(97,98,0,"));
    assert!(text.contains("fn source_len() -> i64 { 2 }"));
    assert!(text.contains("source_leaf_0(i)"));
}

#[test]
fn many_leaves_join_under_eight_way_nodes() {
    let bytes = vec![b'x'; 64 * 9];
    let text = source_module(&bytes);
    assert!(text.contains("fn source_leaf_8(i: i64) -> i64"));
    // Nine leaves make two level-0 nodes (eight and one), then a level-1 root.
    assert!(text.contains("fn source_node_0_0(i: i64) -> i64"));
    assert!(text.contains("fn source_node_0_1(i: i64) -> i64"));
    assert!(text.contains("fn source_node_1_0(i: i64) -> i64"));
    assert!(text.contains("source_node_1_0(i)"));
}
