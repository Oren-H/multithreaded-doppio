import ConLecheX86.FlushCone.Cap16.TopIndZero
import ConLecheX86.FlushCone.Cap16.TopCrecList

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableWords tableAt c5Of ListAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

/-! ## Counts and halves -/

theorem u32At_lt (ws : List (BitVec 64)) (p m : Nat) : u32At ws p m < 2 ^ 32 := by
  unfold u32At fld; exact Nat.mod_lt _ (by decide)

theorem list_ok {ws : List (BitVec 64)} {lim p : Nat} {L : List Nat} (hL : ListAt ws lim p L)
    (hlim : lim ≤ ws.length) (h0 : u32At ws 0 0 = 0) :
    2 * p + 1 + u32At ws p 0 ≤ 2 * ws.length ∧ (p = 0 → listHs ws p = []) ∧
      (∀ h ∈ listHs ws p, h.toNat ∈ L) ∧ (listHs ws p).length < 2 ^ 32 := by
  obtain ⟨h1, h2, h3⟩ := hL
  have hb : 2 * p + 1 + u32At ws p 0 ≤ 2 * ws.length := by
    rw [h2]; unfold listWords at h1; omega
  have hlen := listHs_length ws p hb
  have hl := length_halves ws
  refine ⟨hb, fun hp => ?_, fun h hh => ?_, by rw [hlen]; exact u32At_lt _ _ _⟩
  · subst hp
    apply List.eq_nil_of_length_eq_zero
    rw [hlen, h0]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh
    have hiL : i < L.length := by rw [← h2, ← hlen]; exact hi
    have e := h3 i hiL
    rw [TopCrec.u32At_halves, show 2 * p + (i + 1) = 2 * p + 1 + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some] at e
    have e2 : (listHs ws p)[i] = (halves ws)[2 * p + 1 + i]'(by omega) := by
      simp only [listHs, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    rw [e2, e]
    exact List.getElem_mem _

theorem all_sub (v : CValH) (caps : IndCapsH) : ∀ h ∈ caps.all, h ∈ CInfoH.hs (.indInfo v caps) := by
  intro h hh; simp [CInfoH.hs, IndCapsH.hs, hh]

theorem ctors_sub (v : CValH) (caps : IndCapsH) : ∀ h ∈ caps.ctors, h ∈ CInfoH.hs (.indInfo v caps) := by
  intro h hh; simp [CInfoH.hs, IndCapsH.hs, hh]

theorem word_keep_list {ws : List (BitVec 64)} {o p n : Nat} {vs : List (BitVec 32)}
    (ht : InTile ws o p (listWords n)) (h0 : p = 0 → vs = []) (hj : 2 * p + 1 + vs.length ≤ 2 * ws.length) :
    (setHalves ws (2 * p + 1) vs).getD o 0 = ws.getD o 0 := by
  rcases ht with h | ⟨hp, _⟩ | ⟨hp, _⟩
  · unfold listWords at h; omega
  · have hv := h0 hp
    subst hv
    exact TopCrec.setHalves_nil_getD ws _ (by simpa using hj) o
  · exact getD_setHalves_out ws _ vs hj o (by omega)

theorem word_keep_tab {ws : List (BitVec 64)} {o c nf : Nat} {vs : List (BitVec 32)}
    (ht : InTile ws o c (tableWords nf)) (hc : c ≠ 0) (hj : 2 * c + vs.length ≤ 2 * ws.length) :
    (setHalves ws (2 * c) vs).getD o 0 = ws.getD o 0 := by
  rcases ht with h | ⟨hp, _⟩ | ⟨hp, _⟩
  · unfold tableWords at h; omega
  · exact absurd hp hc
  · exact getD_setHalves_out ws _ vs hj o (by omega)

/-! ## The table's call -/

/-- `curCtors` is not the phase after the table. -/
theorem not_isMapH_curCtors : ¬ IsMapH curCtors := by
  intro h
  have e := h (fun u => u + 1) (.recInfo default 0 0 false [⟨0, 0, .plain, 0⟩])
  simp [curCtors, mapCv, CInfoH.mapH, RecRuleH.mapH] at e

end ConLecheX86.Prove.Cap16.TopInd
