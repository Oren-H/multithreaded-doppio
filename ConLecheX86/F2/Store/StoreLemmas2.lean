import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.FvrFacts2
import ConLecheX86.Prove.Store.StoreLemmas

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store
variable {st : Store}

/-! ## The store after the machine's miss path -/

/-- The model's `mkApp` on a hit of the index: the store is unchanged and the handle is the node's. -/
theorem mkApp2_hit (hwf : st.WF) {f a h : Nat} (hv : st.node? h = some (.e (.app f a))) :
    st.mkApp2 f a = some (h, st) := by
  have hi : st.index[Node.e (.app f a)]? = some h := (hwf.index _ _).mpr hv
  unfold Store.mkApp2 Store.internE2 Store.intern2
  rw [hi]

theorem mkApp2_miss_eq (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap) :
    st.mkApp2 f a = some (st.top,
      { nodes := st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩,
        index := st.index.insert (.e (.app f a)) st.top,
        top := st.top + 3, cap := st.cap,
        res := if st.resOf (.e (.app f a)) then st.res.insert st.top else st.res.erase st.top,
        decl := st.decl, natRes := st.natRes, strRes := st.strRes, ctx := st.ctx }) := by
  have hi := index_app_none hwf hmiss
  unfold Store.mkApp2 Store.internE2 Store.intern2
  rw [hi]
  have hw : (Node.e (.app f a)).units = 3 := rfl
  have hp : placeU st.top (Node.e (.app f a)) = st.top := rfl
  have hfit : (Node.e (.app f a)).fits = true := rfl
  simp only [hw, hp, hfit, Bool.true_and, decide_eq_true_eq, hroom, ite_true]

/-- The model's `mkApp` on a miss with room. -/
theorem mkApp2_miss_of_res (hwf : st.WF) {f a : Nat}
    (hmiss : ∀ h v, st.node? h = some v → keyApp v ≠ some (pack f a))
    (hroom : st.top + 3 ≤ st.cap) :
    ∃ st', st.mkApp2 f a = some (st.top, st') ∧
      st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩ ∧
      st'.top = st.top + 3 ∧ st'.cap = st.cap ∧
      (∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (.app f a)) else st.resBit h)) := by
  refine ⟨_, mkApp2_miss_eq hwf hmiss hroom, rfl, rfl, rfl, ?_⟩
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

/-! ## Unit lists after an insert -/

theorem getD_set_ne2 {l : List (BitVec 32)} {i j : Nat} {x : BitVec 32} (h : i ≠ j) :
    (l.set i x).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self2 {l : List (BitVec 32)} {i : Nat} {x : BitVec 32} (h : i < l.length) :
    (l.set i x).getD i 0 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- A 64-bit word of a unit list reads only its two units. -/
theorem u64At_congr {us us' : List (BitVec 32)} {j : Nat}
    (H : ∀ m, m < j + 2 → us'.getD m 0 = us.getD m 0) : u64At us' j = u64At us j := by
  unfold u64At; rw [H j (by omega), H (j + 1) (by omega)]

/-- `FieldsOK2` reads only units inside the node's footprint (`Node.units`). -/
theorem fieldsOK2_of_eq {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have U : ∀ j, j + 2 ≤ h + v.units → u64At us' j = u64At us j := fun j hj =>
    u64At_congr (fun m hm => H m (by omega))
  rcases v with ((i|⟨i, ty⟩|u|⟨n, ls⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, x, b⟩|x|x|⟨sn, i, e⟩)|
    (_|u|⟨u, w⟩|⟨u, w⟩|n)|hs|(_|⟨p, x⟩|⟨p, k⟩)|x|x)
  all_goals simp only [FieldsOK2] at hf ⊢
  all_goals simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, ite_true] at H U
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [H _ (by omega), H _ (by omega)]; exact hf
  · rw [H _ (by omega), H _ (by omega)]; exact hf
  · rw [H _ (by omega), H _ (by omega)]; exact hf
  · rw [U (h + 2) (by omega), U (h + 6) (by omega)]; exact hf
  · intro hx
    have hx' : x < 2 ^ 64 := hx
    simp only [hx', ite_true] at U
    rw [U _ (by omega)]; exact hf hx
  · rw [U _ (by omega)]; exact hf
  · rw [U (h + 2) (by omega), U (h + 6) (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · rw [U _ (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega)]
    exact hf.2 i hi
  · rw [U _ (by omega)]; exact hf
  · rw [U (h + 2) (by omega), U (h + 6) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega)]
    exact hf.2 j hj
  · refine ⟨by rw [U _ (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega)]
    exact hf.2 j hj

/-- The arena after the miss path writes the node's header unit, then its children `f`, `a` (units 1, 2). -/
theorem ArenaOK2.insert_app {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {f a : Nat}
    {st' : Store}
    (hst' : st'.nodes = st.nodes.insert st.top ⟨.e (.app f a), hdrOf st (.e (.app f a))⟩)
    (hcap : st'.cap = st.cap) (hroom : st.top + 3 ≤ st.cap)
    (hres : ∀ h, st'.resBit h = (if h = st.top then st.resOf (.e (.app f a)) else st.resBit h))
    {w : BitVec 32}
    (hw : HdrOK (w.setWidth 64) (.e (.app f a)) (hdrOf st (.e (.app f a))) (st.resOf (.e (.app f a))))
    (hfvr : FvrW (w.setWidth 64) us (.e (.app f a))) (hk : st.KidsOK (.e (.app f a))) :
    ArenaOK2 st' (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 f)).set (st.top + 2) (BitVec.ofNat 32 a)) := by
  have hlen := har.len
  have h2 := hwf.top_two
  have hold : ∀ m, m < st.top →
      (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 f)).set (st.top + 2) (BitVec.ofNat 32 a)).getD m 0 =
        us.getD m 0 := by
    intro m hm
    rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_ne2 (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_set, hlen, hcap]
  · rw [hold 0 (by omega)]; exact har.unit0
  · rw [hold 1 (by omega)]; exact har.unit1
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt
        rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_self2 (by omega), hres]
        simpa using hw
      · show (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 f)).set (st.top + 2)
            (BitVec.ofNat 32 a)).getD (st.top + 1) 0 = BitVec.ofNat 32 f ∧
          (((us.set st.top w).set (st.top + 1) (BitVec.ofNat 32 f)).set (st.top + 2)
            (BitVec.ofNat 32 a)).getD (st.top + 2) 0 = BitVec.ofNat 32 a
        refine ⟨?_, ?_⟩
        · rw [getD_set_ne2 (by omega), getD_set_self2 (by simp only [List.length_set]; omega)]
        · rw [getD_set_self2 (by simp only [List.length_set]; omega)]
    · simp only [hh, ite_false] at hent
      have hsp := hwf.span h ent hent
      have hwd := Node.units_pos ent.node
      simp only [Handle] at hsp
      obtain ⟨hH, hF⟩ := har.node h ent hent
      refine ⟨?_, ?_⟩
      · unfold hdrAt at hH ⊢
        rw [hold h (by omega), hres h]
        simpa [hh] using hH
      · exact fieldsOK2_of_eq (fun m hm => hold m (by omega)) hF
  · intro h ent hent
    rw [nodes_insert hst'] at hent
    by_cases hh : h = st.top
    · subst hh
      simp only [ite_true, Option.some.injEq] at hent
      subst hent
      refine FvrW.of_kidsOK hwf.toWF hk hold ?_ hfvr
      unfold hdrAt
      rw [getD_set_ne2 (by omega), getD_set_ne2 (by omega), getD_set_self2 (by omega)]
    · simp only [hh, ite_false] at hent
      exact har.fvr_old hwf.toWF hold hent

end ConLecheX86.Prove.Store
