namespace Vesper.ArenaCorrespondence

theorem projected_exact (e : ExprNode) :
    projected e = ⟨e.kind, e.a, e.b, e.c, e.d, e.e, e.start, e.end⟩ := rfl

theorem expression_exact (n : ArenaNode) : projected (expression n) = n := by
  rw [projected_exact]
  rfl

theorem expression_roundtrip (e : ExprNode) : expression (projected e) = e := rfl

def unpack (l : Lit) : ArenaLiteral := ⟨l.kind, l.neg, l.bits, l.hi⟩

theorem literal_exact (l : ArenaLiteral) : unpack (literal l) = l := rfl

theorem node_at_exact (nodes : Array ExprNode) (id : UInt32) :
    node_at nodes id = (nodes[id.toNat]?.map projected).getD ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :=
  row_exact nodes projected id

theorem value_at_exact (values : Array Lit) (id : UInt32) :
    value_at values id = (values[id.toNat]?.map unpack).getD ⟨0, false, 0, 0⟩ :=
  value_exact values unpack id

theorem stage_exact (nodes : Array ExprNode) (values : Array Lit) (h : ArenaNode)
    (tag : UInt8) (b : ArenaBump) :
    let block := node_at nodes h.d
    let suffix := node_at nodes h.c
    stage nodes values h tag b = arena_stage nodes values expression literal suffix
      (node_at nodes suffix.b) block (node_at nodes block.b) tag b := rfl

theorem commit_typed (nodes : Array ExprNode) (h : ArenaNode)
    (id cursor body : UInt32) (r : ArenaRequest) (b : ArenaBump) (address state : UInt64)
    (accepted : (commit nodes h id cursor body r b address state).1 = true) :
    let result := (commit nodes h id cursor body r b address state).2
    node_at result id = {h with c := cursor, d := body} ∧
    (∀ j, j ≠ id → node_at result j = node_at nodes j) ∧
    check_arena_install r b address state = true := by
  have frame := commit_frame nodes expression h id cursor body r b address state accepted
  change node_at (arena_commit nodes expression h id cursor body r b address state).2 id = _ ∧ _
  refine ⟨?_, ?_, frame.2.2.2⟩
  · rw [node_at_exact, frame.2.1]
    exact expression_exact _
  · intro j ne
    have diff : j.toNat ≠ id.toNat := fun eq => ne (UInt32.toNat_inj.mp eq)
    rw [node_at_exact, node_at_exact]
    exact congrArg (fun x : Option ExprNode => (x.map projected).getD ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (frame.2.2.1 _ diff)

theorem typed_word (nodes : Array ExprNode) (values : Array Lit)
    (ty : TypeAt) (tags : ArenaSyntax) (offsets : Array UInt64) (text : Array UInt8)
    (count : UInt64) (id : UInt32) (unary litTag : UInt8) (word : UInt64)
    (opTag : unary ≠ 0) (exprTag : litTag ≠ 0) (integer : tags.integer_kind ≠ 0) :
    arena_checked_word (node_at nodes) (value_at values) ty tags
      offsets text count id unary litTag = some word ↔
    StoredWord nodes projected values unpack ty tags offsets text count id unary litTag word :=
  stored_word_exact nodes projected values unpack ty tags offsets text count id unary litTag
    word opTag exprTag integer

theorem fresh_node (nodes more : Array ExprNode) (n : ArenaNode) (i : Nat)
    (bound : nodes.size + i < 2^32) (row : more[i]? = some (expression n)) :
    node_at (nodes ++ more) (indexWord (nodes.size + i)) = n := by
  rw [node_at_exact, indexWord_exact _ bound, Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, row]
  exact expression_exact _

theorem fresh_literal (values more : Array Lit) (v : ArenaLiteral) (i : Nat)
    (bound : values.size + i < 2^32) (row : more[i]? = some (literal v)) :
    value_at (values ++ more) (indexWord (values.size + i)) = v := by
  rw [value_at_exact, indexWord_exact _ bound, Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, row]
  exact literal_exact _

def payload (es : Array ExprNode) (vs : Array Lit) (id : UInt32) : ArenaLiteral :=
  value_at vs (node_at es (node_at es id).b).a

theorem stage_reads (nodes : Array ExprNode) (values : Array Lit) (h : ArenaNode)
    (tag : UInt8) (b : ArenaBump)
    (n : nodes.size + 5 ≤ 2^32) (k : values.size + 2 ≤ 2^32) :
    let ((state, body), es, vs) := stage nodes values h tag b
    payload es vs state = ⟨tag, false, b.next, 0⟩ ∧
    payload es vs (node_at es body).b = ⟨tag, false, b.address, 0⟩ := by
  rw [stage_exact]
  dsimp only
  rw [staged_exact]
  dsimp only [payload]
  constructor
  · rw [fresh_node _ _ _ 1 (by omega) (by rfl)]
    dsimp only
    erw [fresh_node nodes _ _ 0 (by omega) (by rfl)]
    exact fresh_literal _ _ _ 0 (by omega) rfl
  · rw [fresh_node _ _ _ 4 (by omega) (by rfl)]
    dsimp only
    rw [fresh_node _ _ _ 3 (by omega) (by rfl)]
    dsimp only
    rw [fresh_node _ _ _ 2 (by omega) (by rfl)]
    exact fresh_literal _ _ _ 1 (by omega) rfl

theorem stage_checked (nodes : Array ExprNode) (values : Array Lit) (h : ArenaNode)
    (b : ArenaBump) (ty : TypeAt) (tags : ArenaSyntax)
    (offsets : Array UInt64) (text : Array UInt8) (count : UInt64)
    (unary litTag : UInt8) (cursor : UInt64)
    (n : nodes.size + 5 ≤ 2^32) (k : values.size + 2 ≤ 2^32)
    (read : arena_checked_word (node_at nodes) (value_at values) ty tags
      offsets text count h.c unary litTag = some cursor)
    (callTyped : let call := node_at nodes (node_at nodes h.d).b
                 ty call.start call.end = tags.word_type) :
    let ((state, body), es, vs) := stage nodes values h tags.integer_kind b
    let word := fun id => arena_checked_word (node_at es) (value_at vs) ty tags
      offsets text count id unary litTag
    word state = some b.next ∧ word (node_at es body).b = some b.address := by
  obtain ⟨⟨op, value, _, spelling⟩, typed⟩ := (checked_word_exact ..).mp read
  have bits := stage_reads nodes values h tags.integer_kind b n k
  rw [stage_exact] at bits ⊢
  dsimp only at bits ⊢
  rw [staged_exact] at bits ⊢
  dsimp only at bits ⊢
  constructor
  · apply (checked_word_exact ..).mpr
    constructor
    · unfold HasSuffix
      dsimp only
      rw [fresh_node _ _ _ 1 (by omega) (by rfl)]
      dsimp only
      erw [fresh_node nodes _ _ 0 (by omega) (by rfl)]
      exact ⟨op, value, rfl, spelling⟩
    · unfold WordAt
      dsimp only
      unfold payload at bits
      rw [bits.1, fresh_node _ _ _ 1 (by omega) (by rfl)]
      exact ⟨typed.1, rfl, rfl, rfl, rfl⟩
  · apply (checked_word_exact ..).mpr
    constructor
    · unfold HasSuffix
      dsimp only
      rw [fresh_node _ _ _ 4 (by omega) (by rfl)]
      dsimp only
      rw [fresh_node _ _ _ 3 (by omega) (by rfl)]
      dsimp only
      rw [fresh_node _ _ _ 2 (by omega) (by rfl)]
      exact ⟨op, value, rfl, spelling⟩
    · unfold WordAt
      dsimp only
      unfold payload at bits
      rw [bits.2, fresh_node _ _ _ 4 (by omega) (by rfl)]
      dsimp only
      rw [fresh_node _ _ _ 3 (by omega) (by rfl)]
      exact ⟨callTyped, rfl, rfl, rfl, rfl⟩

end Vesper.ArenaCorrespondence
