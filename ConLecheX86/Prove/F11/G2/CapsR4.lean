import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Caps

open ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf

theorem r_done_frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The descriptor's six written words and the two lists, folded into `capsOut` at `aw`, `cw`. -/
theorem r_done_out {D rt rt' : BitVec 64} {v : IndCapsH} {aw cw : List (BitVec 64)} {Rest : SepProp}
    (h : LpsAt v.all aw ∧ LpsAt v.ctors cw ∧ rt'.toNat = rt.toNat + 8 * aw.length + 8 * cw.length) :
    (D ↦₆₄ capsW0 v) ∗ ((D + 24#64) ↦₆₄ capsW3 v) ∗ ((D + 32#64) ↦₆₄ rt) ∗
      ((D + 40#64) ↦₆₄ (rt + BitVec.ofNat 64 (8 * aw.length))) ∗ ((D + 48#64) ↦₆₄ 0#64) ∗
      ((D + 56#64) ↦₆₄ 0#64) ∗ (rt ↦₆₄* aw) ∗ ((rt + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw) ∗ Rest ⊢
      capsOut D v rt rt' ∗ Rest := by
  have core : (D ↦₆₄ capsW0 v) ∗ (((D + 24#64) ↦₆₄ capsW3 v) ∗ ((D + 32#64) ↦₆₄ rt) ∗
      ((D + 40#64) ↦₆₄ (rt + BitVec.ofNat 64 (8 * aw.length))) ∗ ((D + 48#64) ↦₆₄ 0#64) ∗
      ((D + 56#64) ↦₆₄ 0#64)) ∗ (rt ↦₆₄* aw) ∗ ((rt + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw) ⊢
      capsOut D v rt rt' := by
    unfold capsOut
    refine entails_trans ?_ (sepExists_intro aw)
    refine entails_trans ?_ (sepExists_intro (P := fun cw' : List (BitVec 64) =>
      ⌜LpsAt v.all aw ∧ LpsAt v.ctors cw' ∧ rt'.toNat = rt.toNat + 8 * aw.length + 8 * cw'.length⌝ ∗
        ((D ↦₆₄ capsW0 v) ∗ ((D + 24#64) ↦₆₄* [capsW3 v, rt, rt + BitVec.ofNat 64 (8 * aw.length), 0#64, 0#64]) ∗
          (rt ↦₆₄* aw) ∗ ((rt + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw'))) cw)
    refine entails_trans ?_ (pure_intro h)
    rw [words5]
    exact entails_refl _
  refine entails_trans ?_ (sepConj_mono_left core)
  simp only [sepConj_assoc]
  exact entails_refl _

section Regions

variable [XHost] (T : TierI)

end Regions

end ConLecheX86.Prove.F11.G2.Caps
