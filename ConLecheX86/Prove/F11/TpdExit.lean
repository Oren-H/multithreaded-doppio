import ConLecheX86.Prove.F11.TpdForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)

variable (T : TierI)

/-- A 64-bit comparison reads as the comparison of the numbers the two words hold. -/
theorem beq_of_toNat {x y : BitVec 64} {p q : Nat} (hx : x.toNat = p) (hy : y.toNat = q) :
    (x == y) = decide (p = q) := by
  subst hx; subst hy
  by_cases h : x.toNat = y.toNat
  · rw [decide_eq_true h, beq_iff_eq.2 (BitVec.eq_of_toNat_eq h)]
  · rw [decide_eq_false h, beq_eq_false_iff_ne.2 (fun he => h (by rw [he]))]

/-- A pure factor of a memory assertion is a fact. -/
theorem pure_of_sat {φ : Prop} {P : SepProp} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ P) : φ := by
  obtain ⟨hp, hh, -⟩ := h
  rw [pure_sepConj] at hh
  exact hh.1

variable [XHost]

end ConLecheX86.Prove.F11.PartTpd
