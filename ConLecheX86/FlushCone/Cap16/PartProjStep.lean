import ConLecheX86.FlushCone.Cap16.TopIndArgs
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

/-! ## The table `projC` takes, as `u32`s of the words -/

theorem tabOf_ctor (ws : List (BitVec 64)) (p : Nat) : (tabOf ws p).ctor.toNat = u32At ws p 0 :=
  (u32_lo ws p).symm

theorem tabOf_nparams (ws : List (BitVec 64)) (p : Nat) :
    (tabOf ws p).nparams.toNat = u32At ws (p + 1) 0 := by
  rw [TopCrec.u32At_halves, show 2 * (p + 1) + 0 = 2 * p + 2 by omega]
  all_goals rfl

theorem tabOf_body (ws : List (BitVec 64)) (p : Nat) (h : 2 * p + 4 + tabNF ws p ≤ 2 * ws.length) (i : Nat)
    (hi : i < (tabOf ws p).bodies.length) : (tabOf ws p).bodies[i].toNat = u32At ws (p + 2) i := by
  have hl := length_halves ws
  have hlen := tabOf_length ws p h
  have e2 : (tabOf ws p).bodies[i] = (halves ws)[2 * p + 4 + i]'(by omega) := by
    simp only [tabOf, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
  rw [e2, TopCrec.u32At_halves, show 2 * (p + 2) + i = 2 * p + 4 + i by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem tableAt_hs_mem (ws : List (BitVec 64)) (p : Nat) (c : CInfoH) (h : 2 * p + 4 + tabNF ws p ≤ 2 * ws.length)
    (u : Handle) (hu : u ∈ ProjTableH.hs (tableAt ws p c)) :
    u = c.cv.name ∨ u ∈ c.cv.lps ∨ u ∈ (tabOf ws p).hs := by
  have hlen := tabOf_length ws p h
  simp only [ProjTableH.hs, tableAt, List.mem_cons, List.mem_append, Array.toList_ofFn, List.mem_ofFn] at hu
  rcases hu with h1 | h2 | h3 | ⟨i, hi⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inr ?_)
    have e : u = (tabOf ws p).ctor.toNat := h2.trans (tabOf_ctor ws p).symm
    rw [e]
    exact List.Mem.head _
  · exact Or.inr (Or.inl h3)
  · refine Or.inr (Or.inr (List.mem_cons_of_mem _ ?_))
    have hi' : i.val < (tabOf ws p).bodies.length := by rw [hlen]; exact i.isLt
    rw [← hi, List.mem_map]
    exact ⟨_, List.getElem_mem hi', tabOf_body ws p h i.val hi'⟩

theorem tableAt_written (ws : List (BitVec 64)) (p : Nat) (tab' : ProjTab) (ρ : Handle → Handle) (c : CInfoH)
    (hj : 2 * p + (4 + tab'.bodies.length) ≤ 2 * ws.length)
    (hct : tab'.ctor.toNat = ρ (u32At ws p 0)) (hnp : tab'.nparams.toNat = u32At ws (p + 1) 0)
    (hbl : tab'.bodies.length = u32At ws p 1)
    (hbd : ∀ i (hi : i < tab'.bodies.length), tab'.bodies[i].toNat = ρ (u32At ws (p + 2) i)) :
    tableAt (setHalves ws (2 * p) (projHalves tab')) p (c.mapH ρ) = (tableAt ws p c).mapH ρ := by
  have hj' : 2 * p + (projHalves tab').length ≤ 2 * ws.length := by rw [projHalves_length]; exact hj
  have hH : ∀ d, d < 4 + tab'.bodies.length →
      (halves (setHalves ws (2 * p) (projHalves tab'))).getD (2 * p + d) 0 = (projHalves tab').getD d 0 :=
    fun d hd => halves_getD_in ws (2 * p) _ hj' d (by rw [projHalves_length]; exact hd)
  have u0 : u32At (setHalves ws (2 * p) (projHalves tab')) p 0 = tab'.ctor.toNat := by
    rw [TopCrec.u32At_halves, hH 0 (by omega)]
    all_goals rfl
  have u1 : u32At (setHalves ws (2 * p) (projHalves tab')) p 1 = u32At ws p 1 := by
    rw [TopCrec.u32At_halves, hH 1 (by omega), ← hbl]
    show (BitVec.ofNat 32 tab'.bodies.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hbl]; exact u32At_lt ws p 1)]
  have u2 : u32At (setHalves ws (2 * p) (projHalves tab')) (p + 1) 0 = u32At ws (p + 1) 0 := by
    rw [TopCrec.u32At_halves, show 2 * (p + 1) + 0 = 2 * p + 2 by omega, hH 2 (by omega), ← hnp]
    all_goals rfl
  have ub : ∀ i, i < tab'.bodies.length →
      u32At (setHalves ws (2 * p) (projHalves tab')) (p + 2) i = ρ (u32At ws (p + 2) i) := by
    intro i hi
    rw [TopCrec.u32At_halves, show 2 * (p + 2) + i = 2 * p + (i + 1 + 1 + 1 + 1) by omega, hH _ (by omega)]
    unfold projHalves
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hbd i hi
  have key : ∀ a b : ProjTableH, a.structName = b.structName → a.levelParams = b.levelParams →
      a.numParams = b.numParams → a.ctor = b.ctor → a.numFields = b.numFields → a.bodies = b.bodies → a = b := by
    intro a b h1 h2 h3 h4 h5 h6
    cases a
    cases b
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    rfl
  apply key
  · show (c.mapH ρ).cv.name = ρ c.cv.name
    rw [TopValue.cv_mapH]
    all_goals rfl
  · show (c.mapH ρ).cv.lps = c.cv.lps.map ρ
    rw [TopValue.cv_mapH]
    all_goals rfl
  · exact u2
  · show u32At (setHalves ws (2 * p) (projHalves tab')) p 0 = ρ (u32At ws p 0)
    rw [u0, hct]
  · exact u1
  · show Array.ofFn (fun i : Fin (u32At (setHalves ws (2 * p) (projHalves tab')) p 1) =>
        u32At (setHalves ws (2 * p) (projHalves tab')) (p + 2) i.val) =
      (Array.ofFn (fun i : Fin (u32At ws p 1) => u32At ws (p + 2) i.val)).map ρ
    apply Array.ext (by simp only [Array.size_ofFn, Array.size_map]; exact u1)
    intro i h1 h2
    simp only [Array.getElem_ofFn, Array.getElem_map]
    simp only [Array.size_ofFn] at h1
    exact ub i (by rw [u1] at h1; omega)

/-! ## The step -/

end ConLecheX86.Prove.Cap16.TopInd
