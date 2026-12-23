import ConLecheX86.F2.Prove.F11.DabsModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11

variable {names : List Handle} {lvls : Handle} {holes : List Handle}

/-- A decoding handle of a well-formed store is below `2^32`. -/
theorem handle_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeE h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  obtain ⟨ent, he, -⟩ := entry_of_viewE hv
  have h1 : (h : Nat) + ent.node.words ≤ st.top := (hwf.span h ent he).2
  have h2 : st.top ≤ st.cap := hwf.top_le
  have h3 : st.cap ≤ 2 ^ 32 := hwf.cap_le
  have h4 : 0 < ent.node.words := Node.words_pos ent.node
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h4) h1) (Nat.le_trans h2 h3)

/-- The two children of a constant are below it. -/
theorem const_kids_lt {st : Store} (hwf : st.WF) {e nm us : Handle} (hv : st.viewE? e = some (.const nm us)) :
    nm < e ∧ us < e := by
  have hd := decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def] at hd
  simp only [hv] at hd
  obtain ⟨h1, h2⟩ := (opt2_isSome_iff _ _ _).1 hd
  unfold below at h1 h2
  constructor
  · by_cases hc : nm < e
    · exact hc
    · simp [hc] at h1
  · by_cases hc : us < e
    · exact hc
    · simp [hc] at h2

/-- A node whose tag is none of the six the text tests is returned as it is. -/
theorem taw_leaf {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v)
    (h4 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 4) (h5 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 5)
    (h6 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 6) (h7 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7)
    (h8 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 8) (h11 : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 11) : taw names lvls holes e st = some (e, st) := by
  rw [taw, hv]
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

/-- The const arm. -/
theorem taw_const {st : Store} {e n us : Handle} (hv : st.viewE? e = some (.const n us)) :
    taw names lvls holes e st = some (constVal names lvls holes e n us, st) := by
  rw [taw, hv]

theorem taw_app {st st1 st2 st3 : Store} {e f a f' a' r : Handle} (hv : st.viewE? e = some (.app f a))
    (hf : f < e) (ha : a < e) (h1 : taw names lvls holes f st = some (f', st1))
    (h2 : taw names lvls holes a st1 = some (a', st2)) (h3 : st2.mkApp2 f' a' = some (r, st3)) :
    taw names lvls holes e st = some (r, st3) := by
  rw [taw, hv]
  simp only [hf, ha, and_self, dite_true, h1, h2]
  exact h3

theorem taw_lam {st st1 st2 st3 : Store} {e f a f' a' r : Handle} (hv : st.viewE? e = some (.lam f a))
    (hf : f < e) (ha : a < e) (h1 : taw names lvls holes f st = some (f', st1))
    (h2 : taw names lvls holes a st1 = some (a', st2)) (h3 : st2.mkLam2 f' a' = some (r, st3)) :
    taw names lvls holes e st = some (r, st3) := by
  rw [taw, hv]
  simp only [hf, ha, and_self, dite_true, h1, h2]
  exact h3

theorem taw_pi {st st1 st2 st3 : Store} {e f a f' a' r : Handle} (hv : st.viewE? e = some (.forallE f a))
    (hf : f < e) (ha : a < e) (h1 : taw names lvls holes f st = some (f', st1))
    (h2 : taw names lvls holes a st1 = some (a', st2)) (h3 : st2.mkForallE2 f' a' = some (r, st3)) :
    taw names lvls holes e st = some (r, st3) := by
  rw [taw, hv]
  simp only [hf, ha, and_self, dite_true, h1, h2]
  exact h3

theorem taw_let {st st1 st2 st3 st4 : Store} {e t w b t' w' b' r : Handle}
    (hv : st.viewE? e = some (.letE t w b)) (ht : t < e) (hw : w < e) (hb : b < e)
    (h1 : taw names lvls holes t st = some (t', st1)) (h2 : taw names lvls holes w st1 = some (w', st2))
    (h3 : taw names lvls holes b st2 = some (b', st3)) (h4 : st3.mkLetE2 t' w' b' = some (r, st4)) :
    taw names lvls holes e st = some (r, st4) := by
  rw [taw, hv]
  simp only [ht, hw, hb, and_self, dite_true, h1, h2, h3]
  exact h4

theorem taw_proj {st st1 st2 : Store} {e sn x x' r : Handle} {i : Nat}
    (hv : st.viewE? e = some (.proj sn i x)) (hx : x < e) (h1 : taw names lvls holes x st = some (x', st1))
    (h2 : st1.mkProj2 sn i x' = some (r, st2)) : taw names lvls holes e st = some (r, st2) := by
  rw [taw, hv]
  simp only [hx, dite_true, h1]
  exact h2

/-! ## The const arm's value from the text's names loop -/

theorem findIdx_some' {l : List Handle} {n c : Nat} (hc : c < l.length) (he : l.getD c 0 = n)
    (hlt : ∀ j, j < c → l.getD j 0 ≠ n) : l.findIdx? (· == n) = some c := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hc, ?_, ?_⟩
  · have := he; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at this
    simp [this]
  · intro j hj
    have := hlt j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    simp [this]

theorem findIdx_none' {l : List Handle} {n : Nat} (hlt : ∀ j, j < l.length → l.getD j 0 ≠ n) :
    l.findIdx? (· == n) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have := hlt j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  simp [this]

/-- The levels differ: the constant is kept. -/
theorem constVal_ne {e n us : Handle} (h : us ≠ lvls) : constVal names lvls holes e n us = e := by
  unfold constVal
  simp [h]

/-- No member is named `n`: the constant is kept. -/
theorem constVal_none {e n : Handle} (hlt : ∀ j, j < names.length → names.getD j 0 ≠ n) :
    constVal names lvls holes e n lvls = e := by
  unfold constVal
  simp only [beq_self_eq_true, ite_true]
  rw [findIdx_none' hlt]

/-- The first member named `n` is `c`, and the holes are fewer: the constant is kept. -/
theorem constVal_found_out {e n c : Handle} (hc : c < names.length) (he : names.getD c 0 = n)
    (hlt : ∀ j, j < c → names.getD j 0 ≠ n) (hh : holes.length ≤ c) :
    constVal names lvls holes e n lvls = e := by
  unfold constVal
  simp only [beq_self_eq_true, ite_true]
  rw [findIdx_some' hc he hlt]
  simp only [List.getElem?_eq_none hh]

/-- The first member named `n` is `c`, and there is a hole `c`: its handle. -/
theorem constVal_found {e n c : Handle} (hc : c < names.length) (he : names.getD c 0 = n)
    (hlt : ∀ j, j < c → names.getD j 0 ≠ n) (hh : c < holes.length) :
    constVal names lvls holes e n lvls = holes.getD c 0 := by
  unfold constVal
  simp only [beq_self_eq_true, ite_true]
  rw [findIdx_some' hc he hlt]
  simp only [List.getElem?_eq_getElem hh, List.getD_eq_getElem?_getD, Option.getD_some]

end ConLecheX86.F2.Prove.F11.TargetAbs
