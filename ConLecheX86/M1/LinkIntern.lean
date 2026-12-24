module

public import ConLecheX86.M1.LinkInternAux

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## Interning: find or add -/

theorem empty_WF {cap : Nat} (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32) : (Store.empty cap).WF := by
  have hn : (Store.empty cap).nodes = ∅ := rfl
  have hix : (Store.empty cap).index = ∅ := rfl
  refine
    { top_pos := Nat.le_refl 1, top_le := h1, cap_le := h2, span := ?_, apart := ?_,
      decodes := ?_, fits := ?_, hdr := ?_, index := ?_ }
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent _ _ he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro g ent he; rw [hn, Std.HashMap.getElem?_empty] at he; cases he
  · intro w g
    unfold node?
    rw [hn, hix, Std.HashMap.getElem?_empty, Std.HashMap.getElem?_empty]
    constructor <;> intro hc <;> cases hc

/-- THE INTERN SPEC: under `WF` and with children that decode, a successful intern keeps `WF`, only
grows the store, and puts the node at the returned handle (found: the store is unchanged; added: at
the old top). -/
theorem intern_spec {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hi : st.intern v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.node? h = some v ∧ (st' = st ∨ h = st.top) := by
  rcases intern_cases hi with ⟨hidx, rfl⟩ | ⟨hidx, hfits, hroom, rfl, rfl⟩
  · exact ⟨hwf, Ext.refl _, (hwf.index v h).mp hidx, Or.inl rfl⟩
  · exact ⟨addNode_WF hwf hk hidx hfits hroom, addNode_ext hwf v, addNode_node_top st v,
      Or.inr rfl⟩

/-- The intern gives up only when the node does not fit the machine's fields or the arena is full. -/
theorem intern_none {st : Store} {v : Node} (hi : st.intern v = none) :
    st.index[v]? = none ∧ (v.fits = false ∨ st.cap < st.top + v.words) := by
  unfold intern at hi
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

/-- The resolution bit's writer changes nothing else. -/
theorem setRes_ext (st : Store) (h : Handle) : Ext st (st.setRes h) ∧ Ext (st.setRes h) st := by
  exact ⟨⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩, ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩⟩

theorem setRes_WF {st : Store} (hwf : st.WF) (h : Handle) : (st.setRes h).WF := by
  have hX := (setRes_ext st h).1
  exact
    { top_pos := hwf.top_pos, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

/-- The declaration word's writer changes nothing the store's theorems see. -/
theorem setDecl_ext (st : Store) (n : Handle) (d : Nat) :
    Ext st (st.setDecl n d) ∧ Ext (st.setDecl n d) st := by
  exact ⟨⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩, ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩⟩

theorem setDecl_WF {st : Store} (hwf : st.WF) (n : Handle) (d : Nat) : (st.setDecl n d).WF := by
  have hX := (setDecl_ext st n d).1
  exact
    { top_pos := hwf.top_pos, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

/-- The literal flags' writer changes nothing the store's theorems see. -/
theorem setLitRes_ext (st : Store) (nat : Bool) (str : Bool × Bool) :
    Ext st (st.setLitRes nat str) ∧ Ext (st.setLitRes nat str) st := by
  exact ⟨⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩, ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩⟩

theorem setLitRes_WF {st : Store} (hwf : st.WF) (nat : Bool) (str : Bool × Bool) : (st.setLitRes nat str).WF := by
  have hX := (setLitRes_ext st nat str).1
  exact
    { top_pos := hwf.top_pos, top_le := hwf.top_le, cap_le := hwf.cap_le, span := hwf.span,
      apart := hwf.apart, decodes := fun g ent he => decodes_ext hX (hwf.decodes g ent he),
      fits := hwf.fits,
      hdr := fun g ent he => (hwf.hdr g ent he).trans (hdrOf_congr (fun _ _ => rfl)).symm,
      index := hwf.index }

/-- What `intern` does to the F_RES bits: a found node keeps all bits; a new node's bit is EXACTLY
`resOf` of it, every other bit is unchanged. -/
theorem intern_res {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) :
    (st' = st) ∨ (h = st.top ∧ ∀ g, st'.resBit g = if g = h then st.resOf v else st.resBit g) := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun g => ?_⟩
    unfold resBit
    by_cases hg : g = st.top
    · subst hg
      cases hr : st.resOf v <;>
        simp [addNode, hr, Std.HashSet.contains_insert, Std.HashSet.contains_erase]
    · cases hr : st.resOf v <;>
        simp [addNode, hr, hg, Std.HashSet.contains_insert, Std.HashSet.contains_erase, Ne.symm hg]

/-! ### Per constructor: the decode of the result is the constructor applied to the decodes -/

theorem mkApp_spec {st st' : Store} {f a h : Handle} {ef ea : Expr} (hwf : st.WF)
    (hf : st.decodeE f = some ef) (ha : st.decodeE a = some ea)
    (hi : st.mkApp f a = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.app ef ea) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.app f a)) hwf
    (by simp only [KidsOK, hf, ha, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX hf, decodeE_ext hX ha, opt2]

theorem mkLam_spec {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkLam ty b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lam et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.lam ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkForallE_spec {st st' : Store} {ty b h : Handle} {et eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hb : st.decodeE b = some eb)
    (hi : st.mkForallE ty b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.forallE et eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.forallE ty b)) hwf
    (by simp only [KidsOK, ht, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hb, opt2]

theorem mkLetE_spec {st st' : Store} {ty v b h : Handle} {et ev eb : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hv : st.decodeE v = some ev) (hb : st.decodeE b = some eb)
    (hi : st.mkLetE ty v b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.letE et ev eb) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.letE ty v b)) hwf
    (by simp only [KidsOK, ht, hv, hb, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, decodeE_ext hX hv, decodeE_ext hX hb, opt3]

theorem mkBVar_spec {st st' : Store} {i h : Nat} (hwf : st.WF)
    (hi : st.mkBVar i = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.bvar i) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.bvar i)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]

theorem internFVar_spec {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.internE (.fvar idx ty) = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.fvar (numIn st.ctx h idx) et) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.fvar idx ty)) hwf
    (by simp only [KidsOK, ht, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeE_ext hX ht, Option.map_some, hX.ctx]

/-- Below the door the maker of a variable is the intern. -/
theorem mkFVar_eq {st : Store} {idx : Nat} {ty : Handle} (hi : idx < 2 ^ 29) : st.mkFVar idx ty = st.internE (.fvar idx ty) := by
  unfold Store.mkFVar; rw [if_pos hi]

/-- A variable made with a number of its own has one below `2 ^ 29`. -/
theorem mkFVar_ok {st st' : Store} {idx : Nat} {ty h : Handle} (hi : st.mkFVar idx ty = some (h, st')) :
    idx < 2 ^ 29 ∧ st.internE (.fvar idx ty) = some (h, st') := by
  unfold Store.mkFVar at hi
  split at hi
  · exact ⟨‹_›, hi⟩
  · cases hi

/-- With nothing open the variable is con-leche's with that number. -/
theorem mkFVar_spec {st st' : Store} {idx : Nat} {ty h : Handle} {et : Expr} (hctx : st.ctx = []) (hwf : st.WF)
    (ht : st.decodeE ty = some et) (hi : st.mkFVar idx ty = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.fvar idx et) := by
  obtain ⟨hlow, hi'⟩ := mkFVar_ok hi
  have h3 := internFVar_spec hwf ht hi'
  rwa [hctx, numIn_nil hlow] at h3

theorem mkSort_spec {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkSort u = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.sort lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.sort u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkConst_spec {st st' : Store} {n us h : Handle} {nn : Name} {lus : List Level}
    (hwf : st.WF) (hn : st.decodeN n = some nn) (hus : st.decodeLs us = some lus)
    (hi : st.mkConst n us = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.const nn lus) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.const n us)) hwf
    (by simp only [KidsOK, hn, hus, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeLs_ext hX hus, opt2]

theorem mkNatLit_spec {st st' : Store} {v h : Nat} (hwf : st.WF)
    (hi : st.mkNatLit v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.natVal v)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.natLit v)) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]

theorem mkStrLit_spec {st st' : Store} {sh h : Handle} {x : String} (hwf : st.WF)
    (hs : st.decodeS sh = some x) (hi : st.mkStrLit sh = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.strVal x)) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.strLit sh)) hwf
    (by
      simp only [KidsOK]
      split
      · rw [hs]; rfl
      · rename_i hm
        obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeS (c := sh) (by rw [hs]; rfl))
        exact absurd (Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)) hm) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  have hm : sh < byteMark := by
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (isSome_nodes_of_decodeS (by rw [hs]; rfl))
    exact Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)
  simp only [hm, ↓reduceIte, decodeS_ext hX hs, Option.map_some]

theorem mkByteLit_spec {st st' : Store} {bh h : Handle} {b : ByteArray} (hwf : st.WF)
    (hb : st.decodeB bh = some b) (hi : st.mkByteLit bh = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.lit (.byteArrayVal b)) := by
  have hm : ¬ bh + byteMark < byteMark := Nat.not_lt.2 (Nat.le_add_left ..)
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.strLit (bh + byteMark))) hwf
    (by simp only [KidsOK, hm, ↓reduceIte, Nat.add_sub_cancel, hb, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [hm, ↓reduceIte, Nat.add_sub_cancel, decodeB_ext hX hb, Option.map_some]

theorem mkProj_spec {st st' : Store} {sn e h : Handle} {i : Nat} {nn : Name} {ee : Expr}
    (hwf : st.WF) (hn : st.decodeN sn = some nn) (he : st.decodeE e = some ee)
    (hi : st.mkProj sn i e = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some (.proj nn i ee) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .e (.proj sn i e)) hwf
    (by simp only [KidsOK, hn, he, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeE_view_lt (viewE_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, decodeE_ext hX he, opt2]

theorem mkLZero_spec {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkLZero = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some .zero := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .l .zero) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]

theorem mkLSucc_spec {st st' : Store} {u h : Handle} {lu : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hi : st.mkLSucc u = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.succ lu) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .l (.succ u)) hwf
    (by simp only [KidsOK, hu, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, Option.map_some]

theorem mkLMax_spec {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLMax u v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.max lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .l (.max u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLIMax_spec {st st' : Store} {u v h : Handle} {lu lv : Level} (hwf : st.WF)
    (hu : st.decodeL u = some lu) (hv : st.decodeL v = some lv)
    (hi : st.mkLIMax u v = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.imax lu lv) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .l (.imax u v)) hwf
    (by simp only [KidsOK, hu, hv, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeL_ext hX hu, decodeL_ext hX hv, opt2]

theorem mkLParam_spec {st st' : Store} {n h : Handle} {nn : Name} (hwf : st.WF)
    (hn : st.decodeN n = some nn) (hi : st.mkLParam n = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some (.param nn) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .l (.param n)) hwf
    (by simp only [KidsOK, hn, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeL_view_lt (viewL_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hn, Option.map_some]

theorem internLs_spec {st st' : Store} {hs : List Handle} {h : Handle} {lus : List Level}
    (hwf : st.WF) (hd : st.decodeLList hs = some lus) (hi : st.internLs hs = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some lus := by
  have hk : st.KidsOK (.ls hs) := by
    have h0 := decodeLList_isSome st hs
    rw [hd] at h0
    exact List.all_eq_true.mp h0.symm
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .ls hs) hwf hk hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeLs_view_lt (viewLs_of_node hN) (hwf'.kids_lt hN)]
  exact decodeLList_ext hX hd

theorem mkNAnon_spec {st st' : Store} {h : Handle} (hwf : st.WF)
    (hi : st.mkNAnon = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some .anonymous := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .n .anonymous) hwf
    trivial hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]

theorem mkNStr_spec {st st' : Store} {p x h : Handle} {np : Name} {sx : String} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hx : st.decodeS x = some sx)
    (hi : st.mkNStr p x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some (.str np sx) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .n (.str p x)) hwf
    (by simp only [KidsOK, hp, hx, Option.isSome_some, and_self]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hp, decodeS_ext hX hx, opt2]

theorem mkNNum_spec {st st' : Store} {p h : Handle} {k : Nat} {np : Name} (hwf : st.WF)
    (hp : st.decodeN p = some np) (hi : st.mkNNum p k = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some (.num np k) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .n (.num p k)) hwf
    (by simp only [KidsOK, hp, Option.isSome_some]) hi
  refine ⟨hwf', hX, ?_⟩
  rw [decodeN_view_lt (viewN_of_node hN) (hwf'.kids_lt hN)]
  simp only [decodeN_ext hX hp, Option.map_some]

theorem internS_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (hi : st.internS x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec (v := .s x) hwf trivial hi
  exact ⟨hwf', hX, viewS_of_node hN⟩

theorem internB_spec {st st' : Store} {b : ByteArray} {h : Handle} (hwf : st.WF)
    (hi : st.internB b = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeB h = some b := by
  have hk : st.KidsOK (bytesNode b) := by
    rcases bytesNode_cases b with ⟨s, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;> trivial
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec hwf hk hi
  exact ⟨hwf', hX, viewB_of_node hN⟩

end ConLecheX86.Link
