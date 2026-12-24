import ConLecheX86.Prove.F7.KArm
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.M3a.Shared
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.ProofIrrel

/-! ## The model's runs -/

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {a b : Handle}
variable {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 σ8 : RState} {ta tta w tb ttb w' z uT vT : Handle}

end

/-- A pick `P ⊢ X ∗ ?F` with an open frame, by the heap layer's pick lemmas. -/
syntax "xpickF" : tactic
macro_rules
  | `(tactic| xpickF) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickF)
      | (apply X86WP.Heap.hpick_right; xpickF))

/-- `lvl_equiv`'s answer is not 2: it is `some b`, and `rax` holds `b`. -/
theorem rax_ob {r : BitVec 64} {ob : Option Bool} (h : r.toNat = obCode ob)
    (hb : (BitVec.setWidth 32 r == 2#32) = false) : ∃ b, ob = some b ∧ r.toNat = b.toNat := by
  cases ob with
  | none =>
    have h2 : BitVec.setWidth 32 r = 2#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; rfl)
    rw [h2] at hb; exact absurd hb (by decide)
  | some b => exact ⟨b, rfl, h⟩

/-- The give-up memory: everything but the frame goes into `anyHeap`. -/
syntax "xanyR " term : tactic
macro_rules
  | `(tactic| xanyR $h) => `(tactic| (have h' := any_frame $h; (repeat replace h' := any_absorb h'); exact h'))

/-- One stack word peeled off the top of a region below `r`. -/
theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e4]

theorem sub8_lits (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 ∧ r - 16#64 - 8#64 = r - 24#64 ∧
    r - 24#64 - 8#64 = r - 32#64 ∧ r - 32#64 - 8#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The 40-byte frame of `proof_irrel` (four pushed words and the pad of `subq $8`) cut from the stack area. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  obtain ⟨e16, e24, e32, e40⟩ := sub8_lits r
  have t8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have t16 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have t24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have t32 : (r - 32#64).toNat = r.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have p1 := peel8 (lo := lo) (r := r) (by lia)
  have p2 := peel8 (lo := lo) (r := r - 8#64) (by lia)
  have p3 := peel8 (lo := lo) (r := r - 16#64) (by lia)
  have p4 := peel8 (lo := lo) (r := r - 24#64) (by lia)
  have p5 := peel8 (lo := lo) (r := r - 32#64) (by lia)
  rw [e16] at p2; rw [e24] at p3; rw [e32] at p4; rw [e40] at p5
  rw [p1, p2, p3, p4, p5]

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

end ConLecheX86.Prove.F7.ProofIrrel
