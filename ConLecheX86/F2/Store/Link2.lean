module

public import ConLecheX86.M1.LinkIntern
public import ConLecheX86.M1.LinkLit
public import ConLecheX86.F2.Store.Store2

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The added case of `intern2` -/

/-- The store `intern2` makes when the node is absent (the literal of `Store.intern2`'s add arm). -/
def addNode2 (st : Store) (v : Node) : Store :=
  { nodes := st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩,
    index := st.index.insert v (placeU st.top v),
    top := placeU st.top v + v.units,
    cap := st.cap,
    res := if st.resOf v then st.res.insert (placeU st.top v) else st.res.erase (placeU st.top v),
    decl := st.decl, natRes := st.natRes, strRes := st.strRes, ctx := st.ctx }

/-- The two outcomes of a successful `intern2`. -/
theorem intern2_cases {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    (st.index[v]? = some h ∧ st' = st) ∨
    (st.index[v]? = none ∧ v.fits = true ∧ placeU st.top v + v.units ≤ st.cap ∧ h = placeU st.top v ∧
      st' = addNode2 st v) := by
  unfold intern2 at hi
  split at hi
  · rename_i h0 hidx
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact Or.inl ⟨hidx, rfl⟩
  · rename_i hidx
    split at hi
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact Or.inr ⟨hidx, hc.1, hc.2, rfl, rfl⟩
    · cases hi

theorem addNode2_nodes (st : Store) (v : Node) (g : Handle) :
    (addNode2 st v).nodes[g]? =
      if placeU st.top v = g then some ⟨v, hdrOf st v⟩ else st.nodes[g]? := by
  simp only [addNode2, Std.HashMap.getElem?_insert, beq_iff_eq]

theorem addNode2_node? (st : Store) (v : Node) (g : Handle) :
    (addNode2 st v).node? g = if placeU st.top v = g then some v else st.node? g := by
  unfold node?; rw [addNode2_nodes]; split <;> rfl

theorem addNode2_index (st : Store) (v w : Node) :
    (addNode2 st v).index[w]? = if v = w then some (placeU st.top v) else st.index[w]? := by
  simp only [addNode2, Std.HashMap.getElem?_insert, beq_iff_eq]

/-- Under `WF` no entry starts at or above the top, so the place of a new node is free. -/
theorem _root_.ConLecheX86.Model.Store.WF.place_free2 {st : Store} (hwf : st.WF) (v : Node) :
    st.nodes[placeU st.top v]? = none := by
  cases he : st.nodes[placeU st.top v]? with
  | none => rfl
  | some ent =>
    exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hwf.lt_top he) (top_le_place st.top v))).elim

theorem addNode2_ext {st : Store} (hwf : st.WF) (v : Node) : Ext st (addNode2 st v) := by
  have hpl := top_le_place st.top v
  refine ⟨fun g ent he => ?_, ?_, rfl, rfl⟩
  · have hne : placeU st.top v ≠ g := by have := hwf.lt_top he; homega
    rw [addNode2_nodes, ite_eq_right hne, he]
  · show st.top ≤ placeU st.top v + v.units
    homega

theorem addNode2_node_place (st : Store) (v : Node) :
    (addNode2 st v).node? (placeU st.top v) = some v := by
  rw [addNode2_node?, ite_eq_left rfl]

theorem addNode2_hdrD {st : Store} (v : Node) {c : Handle} (hc : c ≠ placeU st.top v) :
    (addNode2 st v).hdrD c = st.hdrD c := by
  unfold hdrD hdr?; rw [addNode2_nodes, ite_eq_right (Ne.symm hc)]

/-- The add arm keeps M1's `WF` (in words): the new node lies in `[placeU st.top v, placeU st.top v + units)`,
above every old entry, and its word footprint is at most its unit footprint. -/
theorem addNode2_WF {st : Store} {v : Node} (hwf : st.WF) (hk : st.KidsOK v)
    (hidx : st.index[v]? = none) (hfits : v.fits = true)
    (hroom : placeU st.top v + v.units ≤ st.cap) :
    (addNode2 st v).WF := by
  have hx := addNode2_ext hwf v
  have hfree := hwf.place_free2 v
  have hkt := hwf.kidsOK_lt_top hk
  have hpl := top_le_place st.top v
  have hwu := Node.words_le_units v
  refine
    { top_pos := ?_, top_le := ?_, cap_le := ?_, span := ?_, apart := ?_, decodes := ?_,
      fits := ?_, hdr := ?_, index := ?_ }
  · show 1 ≤ placeU st.top v + v.units
    have := hwf.top_pos; homega
  · exact hroom
  · exact hwf.cap_le
  · intro g ent he
    rw [addNode2_nodes] at he
    show 1 ≤ g ∧ g + ent.node.words ≤ placeU st.top v + v.units
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨Nat.le_trans hwf.top_pos hpl, Nat.add_le_add_left hwu _⟩
    · have := hwf.span g ent he
      homega
  · intro h₁ e₁ h₂ e₂ he₁ he₂ hlt
    rw [addNode2_nodes] at he₁ he₂
    split at he₁
    · rename_i hg₁
      split at he₂
      · rename_i hg₂; homega
      · have := hwf.lt_top he₂; homega
    · split at he₂
      · rename_i hg₂
        subst hg₂
        have := (hwf.span h₁ e₁ he₁).2
        homega
      · exact hwf.apart h₁ e₁ h₂ e₂ he₁ he₂ hlt
  · intro g ent he
    rw [addNode2_nodes] at he
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      exact decodes_new hx (addNode2_node_place st v) hk
        (fun c hc => by have := hkt c hc; homega)
    · exact decodes_ext hx (hwf.decodes g ent he)
  · intro g ent he
    rw [addNode2_nodes] at he
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact hfits
    · exact hwf.fits g ent he
  · intro g ent he
    rw [addNode2_nodes] at he
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact (hdrOf_congr (fun c hc => addNode2_hdrD v (by have := hkt c hc; homega))).symm
    · have hg := hwf.lt_top he
      have hn : st.node? g = some ent.node := by unfold node?; rw [he]; rfl
      have hkl := hwf.kids_lt hn
      rw [hwf.hdr g ent he]
      exact (hdrOf_congr (fun c hc => addNode2_hdrD v (by have := hkl c hc; homega))).symm
  · intro w g
    rw [addNode2_index, addNode2_node?]
    by_cases hw : v = w
    · subst hw
      rw [ite_eq_left rfl]
      by_cases hg : placeU st.top v = g
      · subst hg; rw [ite_eq_left rfl]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [ite_eq_right hg]
        constructor
        · intro h; exact absurd (Option.some.inj h) hg
        · intro h; rw [← hwf.index, hidx] at h; cases h
    · rw [ite_eq_right hw]
      by_cases hg : placeU st.top v = g
      · subst hg
        rw [ite_eq_left rfl]
        constructor
        · intro h; rw [hwf.index, node_none hfree] at h; cases h
        · intro h; exact absurd (Option.some.inj h) hw
      · rw [ite_eq_right hg]
        exact hwf.index w g

/-- The add arm keeps `WF2` (in units, with the parity fact): the fields that do not read the layout are
`addNode2_WF`'s; span, apart and parity are proved in units. -/
theorem addNode2_WF2 {st : Store} {v : Node} (hwf : st.WF2) (hk : st.KidsOK v)
    (hidx : st.index[v]? = none) (hfits : v.fits = true)
    (hroom : placeU st.top v + v.units ≤ st.cap) :
    (addNode2 st v).WF2 := by
  have hw := addNode2_WF hwf.toWF hk hidx hfits hroom
  have hpl := top_le_place st.top v
  have hup := Node.units_pos v
  refine
    { top_two := ?_, top_le := hroom, cap_le := hwf.cap_le, span := ?_, apart := ?_,
      parity := ?_, decodes := hw.decodes, fits := hw.fits, hdr := hw.hdr, index := hw.index }
  · show 2 ≤ placeU st.top v + v.units
    have := hwf.top_two; homega
  · intro g ent he
    rw [addNode2_nodes] at he
    show 2 ≤ g ∧ g + ent.node.units ≤ placeU st.top v + v.units
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨Nat.le_trans hwf.top_two hpl, Nat.le_refl _⟩
    · have := hwf.span g ent he
      homega
  · intro h₁ e₁ h₂ e₂ he₁ he₂ hlt
    rw [addNode2_nodes] at he₁ he₂
    split at he₁
    · rename_i hg₁
      split at he₂
      · rename_i hg₂; homega
      · have := hwf.toWF.lt_top he₂; homega
    · split at he₂
      · rename_i hg₂
        subst hg₂
        have := (hwf.span h₁ e₁ he₁).2
        homega
      · exact hwf.apart h₁ e₁ h₂ e₂ he₁ he₂ hlt
  · intro g ent he hs
    rw [addNode2_nodes] at he
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      exact place_even (v := v) hs
    · exact hwf.parity g ent he hs

/-! ## Interning, second form: find or add -/

/-- THE INTERN SPEC, second form, under M1's `WF`: a successful `intern2` keeps `WF`, only grows the store, and
puts the node at the returned handle (found: the store is unchanged; added: at `placeU st.top v`). -/
theorem intern2_spec {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.node? h = some v ∧ (st' = st ∨ h = placeU st.top v) := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨hidx, hfits, hroom, rfl, rfl⟩
  · exact ⟨hwf, Ext.refl _, (hwf.index v h).mp hidx, Or.inl rfl⟩
  · exact ⟨addNode2_WF hwf hk hidx hfits hroom, addNode2_ext hwf v, addNode2_node_place st v,
      Or.inr rfl⟩

/-- THE INTERN SPEC, second form, under `WF2`: the same, keeping `WF2`. -/
theorem intern2_spec_WF2 {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF2) (hk : st.KidsOK v)
    (hi : st.intern2 v = some (h, st')) :
    st'.WF2 ∧ Ext st st' ∧ st'.node? h = some v ∧ (st' = st ∨ h = placeU st.top v) := by
  rcases intern2_cases hi with ⟨hidx, rfl⟩ | ⟨hidx, hfits, hroom, rfl, rfl⟩
  · exact ⟨hwf, Ext.refl _, (hwf.index v h).mp hidx, Or.inl rfl⟩
  · exact ⟨addNode2_WF2 hwf hk hidx hfits hroom, addNode2_ext hwf.toWF v,
      addNode2_node_place st v, Or.inr rfl⟩

/-- `intern2` gives up only when the node does not fit the machine's fields or the arena is full. -/
theorem intern2_none {st : Store} {v : Node} (hi : st.intern2 v = none) :
    st.index[v]? = none ∧ (v.fits = false ∨ st.cap < placeU st.top v + v.units) := by
  unfold intern2 at hi
  split at hi
  · cases hi
  · rename_i hidx
    refine ⟨hidx, ?_⟩
    split at hi
    · cases hi
    · rename_i hc
      cases hf : v.fits
      · exact Or.inl rfl
      · simp only [hf, Bool.true_and, decide_eq_true_eq] at hc
        exact Or.inr (Nat.lt_of_not_le hc)

/-- What `intern2` does to the F_RES bits: a found node keeps all bits; a new node's bit is EXACTLY `resOf` of it,
every other bit is unchanged. -/
theorem intern2_res {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) :
    (st' = st) ∨
      (h = placeU st.top v ∧ ∀ g, st'.resBit g = if g = h then st.resOf v else st.resBit g) := by
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun g => ?_⟩
    unfold resBit
    by_cases hg : g = placeU st.top v
    · subst hg
      cases hr : st.resOf v <;>
        simp [addNode2, hr, Std.HashSet.contains_insert, Std.HashSet.contains_erase]
    · cases hr : st.resOf v <;>
        simp [addNode2, hr, hg, Std.HashSet.contains_insert, Std.HashSet.contains_erase, Ne.symm hg]

/-! ## The empty store and the writers, second form -/

theorem empty2_WF2 {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) : (Store.empty2 cap).WF2 := by
  have hn : (Store.empty2 cap).nodes = ∅ := rfl
  have hix : (Store.empty2 cap).index = ∅ := rfl
  refine
    { top_two := Nat.le_refl 2, top_le := h1, cap_le := h2, span := ?_, apart := ?_,
      parity := ?_, decodes := ?_, fits := ?_, hdr := ?_, index := ?_ }
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent _ _ he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro w g
    unfold node?
    rw [hn, hix, Std.HashMap.getElem?_empty, Std.HashMap.getElem?_empty]
    constructor <;> intro hc <;> cases hc

theorem empty2_WF {cap : Nat} (h1 : 2 ≤ cap) (h2 : cap ≤ 2 ^ 32) : (Store.empty2 cap).WF :=
  (empty2_WF2 h1 h2).toWF

theorem setDecl_WF2 {st : Store} (hwf : st.WF2) (n : Handle) (d : Nat) : (st.setDecl n d).WF2 := by
  have hX := (setDecl_ext st n d).1
  exact
    { top_two := hwf.top_two, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, parity := hwf.parity,
      decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

theorem setLitRes_WF2 {st : Store} (hwf : st.WF2) (nat : Bool) (str : Bool × Bool) :
    (st.setLitRes nat str).WF2 := by
  have hX := (setLitRes_ext st nat str).1
  exact
    { top_two := hwf.top_two, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, parity := hwf.parity,
      decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

/-! ### Per constructor: the decode of the result is the constructor applied to the decodes -/

theorem mkApp2_spec {st st' : Store} {f a h : Handle} {ef ea : Expr} (hwf : st.WF)
    (hf : st.decodeE f = some ef) (ha : st.decodeE a = some ea)
    (hi : st.mkApp2 f a = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.app ef ea) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.app f a)) hwf
    (by simp only [KidsOK, hf, ha, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX hf, decodeE_ext hX ha, opt2]

theorem mkLam2_spec {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkLam2 ty b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lam et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.lam ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkForallE2_spec {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkForallE2 ty b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.forallE et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.forallE ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkLetE2_spec {st st' : Store} {ty v b h : Handle} {et ev eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hv : st.decodeE v = some ev) (hb : st.decodeE b = some eb)
    (hi : st.mkLetE2 ty v b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.letE et ev eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.letE ty v b)) hwf
    (by simp only [KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hv, decodeE_ext hX hb, opt3]

theorem mkBVar2_spec {st st' : Store} {i h : Nat} (hwf : st.WF)
    (hi : st.mkBVar2 i = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.bvar i) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.bvar i)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]

theorem internFVar2_spec {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.internE2 (.fvar idx ty) = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.fvar (numIn st.ctx h idx) et) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.fvar idx ty)) hwf
    (by simp only [KidsOK, ht, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, Option.map_some, hX.ctx]

/-- Below `2 ^ 29` the maker is the plain one. -/
theorem mkFVar2_eq {st : Store} {idx : Nat} {ty : Handle} (hi : idx < 2 ^ 29) : st.mkFVar2 idx ty = st.internE2 (.fvar idx ty) := by
  unfold Store.mkFVar2; rw [ite_eq_left hi]

/-- A variable made with a number of its own has one below `2 ^ 29`. -/
theorem mkFVar2_ok {st st' : Store} {idx : Nat} {ty h : Handle} (hi : st.mkFVar2 idx ty = some (h, st')) :
    idx < 2 ^ 29 ∧ st.internE2 (.fvar idx ty) = some (h, st') := by
  unfold Store.mkFVar2 at hi
  split at hi
  · exact ⟨‹_›, hi⟩
  · cases hi

/-- With nothing open the variable is con-leche's with that number. -/
theorem mkFVar2_spec {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hctx : st.ctx = []) (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.mkFVar2 idx ty = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.fvar idx et) := by
  obtain ⟨hlow, hi'⟩ := mkFVar2_ok hi
  have h3 := internFVar2_spec hwf ht hi'
  rwa [hctx, numIn_nil hlow] at h3

theorem mkSort2_spec {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkSort2 u = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.sort lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.sort u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkConst2_spec {st st' : Store} {n us h : Handle} {nn : Name} {lus : List Level}
    (hwf : st.WF) (hn : st.decodeN n = some nn) (hus : st.decodeLs us = some lus)
    (hi : st.mkConst2 n us = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.const nn lus) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.const n us)) hwf
    (by simp only [KidsOK, hn, hus, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeLs_ext hX hus, opt2]

theorem mkNatLit2_spec {st st' : Store} {v h : Nat} (hwf : st.WF)
    (hi : st.mkNatLit2 v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.natLit v)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]

theorem mkStrLit2_spec {st st' : Store} {sh h : Handle} {x : String} (hwf : st.WF)
    (hs : st.decodeS sh = some x) (hi : st.mkStrLit2 sh = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.strVal x)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.strLit sh)) hwf
    (kidsOK_strLit hwf hs) hi
  exact ⟨hwf', hX, decodeE_strLit_node hwf hX hwf' hs hN⟩

theorem mkByteLit2_spec {st st' : Store} {bh h : Handle} {b : ByteArray} (hwf : st.WF)
    (hb : st.decodeB bh = some b) (hi : st.mkByteLit2 bh = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.byteArrayVal b)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.strLit (bh + byteMark))) hwf (kidsOK_byteLit hb) hi
  exact ⟨hwf', hX, decodeE_byteLit_node hX hwf' hb hN⟩

theorem mkProj2_spec {st st' : Store} {sn e h : Handle} {i : Nat} {nn : Name} {ee : Expr}
    (hwf : st.WF) (hn : st.decodeN sn = some nn) (he : st.decodeE e = some ee)
    (hi : st.mkProj2 sn i e = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.proj nn i ee) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .e (.proj sn i e)) hwf
    (by simp only [KidsOK, hn, he, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeE_ext hX he, opt2]

theorem mkLZero2_spec {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkLZero2 = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some .zero := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .l .zero) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]

theorem mkLSucc2_spec {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkLSucc2 u = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.succ lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .l (.succ u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkLMax2_spec {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLMax2 u v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.max lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .l (.max u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLIMax2_spec {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLIMax2 u v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.imax lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .l (.imax u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLParam2_spec {st st' : Store} {n h : Handle} {nn : Name} (hwf : st.WF)
    (hn : st.decodeN n = some nn) (hi : st.mkLParam2 n = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.param nn) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .l (.param n)) hwf
    (by simp only [KidsOK, hn, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, Option.map_some]

theorem internLs2_spec {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLs2 hs = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .ls hs) hwf hk hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeLs_view_lt (viewLs_of_node hN) (hwf'.kids_lt hN)]
  exact decodeLList_ext hX hd

theorem mkNAnon2_spec {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkNAnon2 = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some .anonymous := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .n .anonymous) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]

theorem mkNStr2_spec {st st' : Store} {p x h : Handle} {np : Name} {sx : String} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx)
    (hi : st.mkNStr2 p x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some (.str np sx) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .n (.str p x)) hwf
    (by simp only [KidsOK, hp, hx, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hp, decodeS_ext hX hx, opt2]

theorem mkNNum2_spec {st st' : Store} {p h : Handle} {k : Nat} {np : Name} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hi : st.mkNNum2 p k = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some (.num np k) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .n (.num p k)) hwf
    (by simp only [KidsOK, hp, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hp, Option.map_some]

theorem internS2_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internS2 x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec (v := .s x) hwf trivial hi
  exact ⟨hwf', hX, viewS_of_node hN⟩

theorem internB2_spec {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF)
    (hi : st.internB2 b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeB h = some b := by
  obtain ⟨hwf', hX, hN, -⟩ := intern2_spec hwf (kidsOK_bytes st b) hi
  exact ⟨hwf', hX, viewB_of_node hN⟩

end ConLecheX86.Link
