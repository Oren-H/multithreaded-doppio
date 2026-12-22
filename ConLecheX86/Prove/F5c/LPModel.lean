import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3a.LevelInst
import ConLecheX86.M3a.RM

namespace ConLecheX86.Prove.F5c

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk

/-! ## The levels a walk may read -/

/-- The levels a walk with the lists `ksL`, `vsL` may read (the first `min` of `vsL`: `lpLookupS` stops at the
shorter list) decode. -/
def LvOK (ksL vsL : List Handle) (st : Store) : Bool :=
  (vsL.take (min ksL.length vsL.length)).all (fun v => (st.decodeL v).isSome)

/-- A level decodes in a larger store. -/
theorem isSomeL_ext {st st' : Store} (hx : Ext st st') {x : Handle} (hs : (st.decodeL x).isSome) :
    (st'.decodeL x).isSome := by
  cases hd : st.decodeL x with
  | none => rw [hd] at hs; cases hs
  | some X => rw [decodeL_ext hx hd]; rfl

theorem lvOK_ext {ksL vsL : List Handle} {st st' : Store} (hx : Ext st st') (h : LvOK ksL vsL st = true) :
    LvOK ksL vsL st' = true := by
  unfold LvOK at h ⊢
  exact List.all_eq_true.mpr fun v hv => isSomeL_ext hx (List.all_eq_true.mp h v hv)

/-! The equations of `lpLookupS`, by `rfl` (no equation lemma of M3a's definition is generated here). -/

theorem lp_lookup_nil_l (us : List Handle) (n : Handle) : lpLookupS [] us n = none := rfl

theorem lp_lookup_nil_r (ks : List Handle) (n : Handle) : lpLookupS ks [] n = none := by
  cases ks <;> rfl

theorem lp_lookup_cons (k : Handle) (ks : List Handle) (u : Handle) (us : List Handle) (n : Handle) :
    lpLookupS (k :: ks) (u :: us) n = if k == n then some u else lpLookupS ks us n := rfl

/-- `lpLookupS` gives a level of the first `min` of `vsL`. -/
theorem lpLookupS_mem {ks us : List Handle} {n u : Handle} (h : lpLookupS ks us n = some u) :
    u ∈ us.take (min ks.length us.length) := by
  induction ks generalizing us with
  | nil => rw [lp_lookup_nil_l] at h; cases h
  | cons k ks ih =>
    cases us with
    | nil => rw [lp_lookup_nil_r] at h; cases h
    | cons u' us =>
      simp only [List.length_cons, Nat.add_min_add_right, List.take_succ_cons, List.mem_cons]
      rw [lp_lookup_cons] at h
      split at h
      · cases h; exact Or.inl rfl
      · exact Or.inr (ih h)

/-- A level the lookup gives decodes. -/
theorem lp_lookup_dec {ks us : List Handle} {st : Store} (hl : LvOK ks us st = true) {n u : Handle}
    (h : lpLookupS ks us n = some u) : (st.decodeL u).isSome := by
  unfold LvOK at hl
  exact List.all_eq_true.mp hl u (lpLookupS_mem h)

/-! ## Store helpers -/

/-- The header flag of a present node is kept by a larger store. -/
theorem lp_hasLP_ext {st st' : Store} (hx : Ext st st') {x : Handle} {v : Node} (hn : st.node? x = some v) :
    st'.hasLP x = st.hasLP x := by
  have hn' : (st.nodes[x]?).map Entry.node = some v := hn
  cases he : st.nodes[x]? with
  | none => rw [he] at hn'; cases hn'
  | some ent =>
    have e : st'.hdrD x = st.hdrD x := by
      delta Store.hdrD Store.hdr?
      rw [hx.nodes x ent he, he]
    exact congrArg (fun d => d.lp) e

theorem lp_kids_sort {st : Store} (hwf : st.WF) {h u : Handle} (hv : st.viewE? h = some (.sort u)) :
    (st.decodeL u).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  simpa using this

theorem lp_kids_const {st : Store} (hwf : st.WF) {h n vs : Handle} (hv : st.viewE? h = some (.const n vs)) :
    (st.decodeN n).isSome ∧ (st.decodeLs vs).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  exact opt2_isSome_left this

theorem lp_kids_fvar {st : Store} (hwf : st.WF) {h ty : Handle} {idx : Nat}
    (hv : st.viewE? h = some (.fvar idx ty)) : (st.decodeE ty).isSome := by
  have := decodeE_isSome_view hwf hv
  rw [decodeE_of_view hwf hv] at this
  simpa using this

/-- The levels of a decodable level-list node decode. -/
theorem lp_ls_kids {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ hs, st.viewLs? h = some hs ∧ ∀ v ∈ hs, (st.decodeL v).isSome := by
  obtain ⟨Vs, hVs⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hs, hv, -, hl⟩ := decodeLs_inv hVs
  refine ⟨hs, hv, ?_⟩
  have h0 := decodeLList_isSome st hs
  rw [hl] at h0
  exact List.all_eq_true.mp h0.symm

/-! ## The level walks -/

section ListMap

variable {ks us : List Handle}

/-! The equations of `substLsW`, by `rfl` (no equation lemma of M3a's definition is generated here). -/

end ListMap

/-! ## The memo-free walk on stores (internal: `instLPGo memoNever` with the memo removed) -/

/-! ## The memo-free walk keeps an empty memo -/

/-! ## The memo-free walk on stores -/

/-! ## The run facts of the store walk -/

/-! ## Any memo policy gives the memo-free walk's answer -/

/-! ## The arms of the memo-free walk (forward form) -/

section Arms

variable {ks us : List Handle}

/-! ## The level-list node -/

end Arms

end ConLecheX86.Prove.F5c
