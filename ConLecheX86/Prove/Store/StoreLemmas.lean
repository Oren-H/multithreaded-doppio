import ConLecheX86.Prove.Store.Views

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

/-! ## Packing two handles -/

theorem pack_toNat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (pack x y).toNat = x + y * 2 ^ 32 := by
  unfold pack
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

theorem pack_inj {x y x' y' : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hx' : x' < 2 ^ 32)
    (hy' : y' < 2 ^ 32) (h : pack x y = pack x' y') : x = x' ∧ y = y' := by
  have e := congrArg BitVec.toNat h
  rw [pack_toNat hx hy, pack_toNat hx' hy'] at e
  omega

theorem pack_ne_zero {x y : Nat} (hx : 1 ≤ x) (hx2 : x < 2 ^ 32) (hy : y < 2 ^ 32) : pack x y ≠ 0 := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [pack_toNat hx2 hy] at e
  simp at e
  omega

/-! ## Handles of a well-formed store -/

/-- `node?` in terms of the entry map. -/
theorem node?_eq_some {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  unfold Store.node? at hv
  exact Option.map_eq_some_iff.mp hv

/-- A live handle lies in `[1, 2^32)`. -/
theorem handle_bounds {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    1 ≤ h ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 := hwf.span h ent hent
  have h2 := Node.words_pos ent.node
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  simp only [Handle] at h1 ⊢
  omega

/-- A live handle lies below `top`. -/
theorem lt_top_of_nodes {st : Store} (hwf : st.WF) {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) : h < st.top := by
  have h1 := hwf.span h ent hent
  have h2 := Node.words_pos ent.node
  simp only [Handle] at h1 ⊢
  omega

/-- A handle that decodes as an expression is live. -/
theorem live_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) :
    ∃ v, st.node? h = some (.e v) := by
  have hne : st.viewE? h ≠ none := by
    intro h0
    rw [Store.decodeE, h0] at hd
    simp at hd
  unfold Store.viewE? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

variable {st : Store}

/-! ## The store after the machine's miss path -/

/-- The model's `mkApp` on a hit of the index: the store is unchanged and the handle is the node's. -/
theorem mkApp_hit (hwf : st.WF) {f a h : Nat} (hv : st.node? h = some (.e (.app f a))) :
    st.mkApp f a = some (h, st) := by
  have hi : st.index[Node.e (.app f a)]? = some h := (hwf.index _ _).mpr hv
  unfold Store.mkApp Store.internE Store.intern
  rw [hi]

/-- The index has no entry for an app node whose key no live node has. -/
theorem index_app_none (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a)) :
    st.index[Node.e (.app f a)]? = none := by
  cases hi : st.index[Node.e (.app f a)]? with
  | none => rfl
  | some h =>
    have hv := (hwf.index _ _).mp hi
    exact absurd rfl (hmiss h _ hv)

theorem mkApp_miss_eq (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap) :
    st.mkApp f a = some (st.top,
      { nodes := st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩,
        index := st.index.insert (.e (.app f a)) st.top,
        top := st.top + 3, cap := st.cap,
        res := if st.resOf (.e (.app f a)) then st.res.insert st.top else st.res.erase st.top,
        decl := st.decl, natRes := st.natRes, strRes := st.strRes }) := by
  have hi := index_app_none hwf hmiss
  unfold Store.mkApp Store.internE Store.intern
  rw [hi]
  have hw : (Node.e (.app f a)).words = 3 := rfl
  have hfit : (Node.e (.app f a)).fits = true := rfl
  simp only [hw, hfit, Bool.true_and, decide_eq_true_eq, hroom, ite_true]

/-- The model's `mkApp` on a miss with room. -/
theorem mkApp_miss_of_res (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap) :
    ∃ st', st.mkApp f a = some (st.top, st') ∧
      st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩ ∧
      st'.top = st.top + 3 ∧ st'.cap = st.cap ∧
      (∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (.app f a)) else st.resBit h)) := by
  refine ⟨_, mkApp_miss_eq hwf hmiss hroom, rfl, rfl, rfl, ?_⟩
  intro h
  unfold Store.resBit
  by_cases hh : h = st.top
  · subst hh
    by_cases hr : st.resOf (.e (.app f a)) = true
    · simp [hr]
    · simp [hr]
  · have hb : (st.top == h) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hh e.symm
    simp only [hh, ite_false]
    split
    · simp only [Std.HashSet.contains_insert, hb, Bool.false_or]
    · simp only [Std.HashSet.contains_erase, hb, Bool.not_false, Bool.true_and]

/-- The model's `mkApp` on a miss with room: the node is added at `top`. -/
theorem mkApp_miss (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hroom : st.top + 3 ≤ st.cap) :
    ∃ st', st.mkApp f a = some (st.top, st') ∧
      st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩ ∧
      st'.top = st.top + 3 ∧ st'.cap = st.cap ∧
      (∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (.app f a)) else st.resBit h)) := by
  exact mkApp_miss_of_res hwf hmiss hroom

/-! ## Word lists and the entry map after an insert -/

theorem getD_set_ne {l : List (BitVec 64)} {i j : Nat} {x : BitVec 64} (h : i ≠ j) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self {l : List (BitVec 64)} {i : Nat} {x : BitVec 64} (h : i < l.length) :
    (l.set i x).getD i 0 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- Every node takes at least two words (header + one more). -/
theorem two_le_words (v : Node) : 2 ≤ v.words := by
  unfold Node.words; split <;> (try split) <;> omega

/-- `FieldsOK` reads only words inside the node's footprint. -/
theorem fieldsOK_of_eq {ws ws' : List (BitVec 64)} {h : Nat} {v : Node}
    (H : ∀ m, m < h + v.words → ws'.getD m 0 = ws.getD m 0) (hf : FieldsOK ws h v) :
    FieldsOK ws' h v := by
  have h1 : ws'.getD (h + 1) 0 = ws.getD (h + 1) 0 := H _ (by have := two_le_words v; omega)
  cases v with
  | e v =>
    cases v <;> simp only [FieldsOK] at hf ⊢ <;>
      first
        | (rw [h1, H (h + 3) (by simp only [Node.words]; omega)]; exact hf)
        | (rw [h1]; exact hf)
  | l v => cases v <;> simp only [FieldsOK] at hf ⊢ <;> first | exact hf | (rw [h1]; exact hf)
  | ls us =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 2 + i / 2) (by simp only [Node.words]; omega)]
    exact hf.2 i hi
  | n v =>
    cases v <;> simp only [FieldsOK] at hf ⊢ <;>
      first
        | exact hf
        | (rw [h1, H (h + 3) (by simp only [Node.words]; omega)]; exact hf)
        | (rw [h1]; exact hf)
  | s x =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun j hj => ?_⟩
    rw [H (h + 2 + j) (by simp only [Node.words]; omega)]
    exact hf.2 j hj
  | bs x =>
    simp only [FieldsOK] at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun j hj => ?_⟩
    rw [H (h + 2 + j) (by simp only [Node.words]; omega)]
    exact hf.2 j hj

theorem nodes_insert {st st' : Store} {e : Entry} (hst' : st'.nodes = st.nodes.insert st.top e) (h : Nat) :
    st'.nodes[h]? = if h = st.top then some e else st.nodes[h]? := by
  rw [hst', Std.HashMap.getElem?_insert]
  by_cases hh : h = st.top
  · subst hh; simp
  · have : (st.top == h) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hh e.symm
    simp only [this, hh]; rfl

/-- The arena after the miss path writes the node's word 1, its cache word 2 (zero) and its header. -/
theorem ArenaOK.insert_app {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {f a : Nat} {st' : Store}
    (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩)
    (hcap : st'.cap = st.cap) (hroom : st.top + 3 ≤ st.cap)
    (hres : ∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (.app f a)) else st.resBit h))
    {w : BitVec 64} (hw : HdrOK w (.e (.app f a)) (hdrOf st (.e (.app f a))) (st.resOf (.e (.app f a)))) :
    ArenaOK st' (((ws.set (st.top + 1) (pack f a)).set (st.top + 2) 0).set st.top w) := by
  have hlen := har.len
  have hold : ∀ m, m < st.top →
      (((ws.set (st.top + 1) (pack f a)).set (st.top + 2) 0).set st.top w).getD m 0 = ws.getD m 0 := by
    intro m hm
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [List.length_set, hlen, hcap]
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine ⟨?_, ?_⟩
      · rw [getD_set_self (by simp only [List.length_set]; omega), hres]
        simpa using hw
      · show (((ws.set (st.top + 1) (pack f a)).set (st.top + 2) 0).set st.top w).getD (st.top + 1) 0 =
          pack f a
        rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_self (by omega)]
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd := Node.words_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · rw [hold h (by omega), hres h]
        simpa [hh] using hH
      · exact fieldsOK_of_eq (fun m hm => hold m (by omega)) hF

end ConLecheX86.Prove.Store
