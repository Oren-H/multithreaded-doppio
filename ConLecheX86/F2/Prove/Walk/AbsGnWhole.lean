import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.CallHeW
import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.AbsGnLeft
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

/-! ## The stack -/

theorem area_words3 {r v1 v2 v3 v4 : BitVec 64} {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 32#64 - BitVec.ofNat 64 (dd - 32)) (dd - 32) ⊢ memRegion (r - BitVec.ofNat 64 dd) dd := by
  have hs := memRegion_split_top (d := dd) (n := 32) (r := r) h hd
  have e1 := memRegion_split (r - BitVec.ofNat 64 32) 8 24 (by decide)
  have e2 := memRegion_split (r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8) 8 16 (by decide)
  have e3 := memRegion_split (r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by decide)
  have a1 : r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have a2 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have a3 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have a4 : r - 32#64 - BitVec.ofNat 64 (dd - 32) = r - BitVec.ofNat 64 dd := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1] at e1 e2 e3
  rw [a2] at e2 e3
  rw [a3] at e3
  rw [hs, show memRegion (r - BitVec.ofNat 64 32) 32 = _ from e1, e2, e3, a4]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))
    (Entails.of_eq ?_)
  show _ = (memRegion (r - 32#64) 8 ∗ _) ∗ _
  ac_rfl

theorem area_words5 {r v1 v2 v3 v4 v5 v6 : BitVec 64} {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 32#64) ↦₆₄ v4) ∗ ((r - 40#64) ↦₆₄ v5) ∗ ((r - 48#64) ↦₆₄ v6) ∗
      memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) ⊢ memRegion (r - BitVec.ofNat 64 dd) dd := by
  refine entails_trans ?_ (area_words3 (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (by lia) hd)
  have hs := memRegion_split_top (d := dd - 32) (n := 16) (r := r - 32#64) (by lia) (by lia)
  have e1 := memRegion_split (r - 32#64 - BitVec.ofNat 64 16) 8 8 (by decide)
  have a1 : r - 32#64 - BitVec.ofNat 64 16 = r - 48#64 := by bv_omega
  have a2 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by bv_omega
  have a3 : dd - 32 - 16 = dd - 48 := by lia
  have a4 : r - 48#64 - BitVec.ofNat 64 (dd - 48) = r - 32#64 - BitVec.ofNat 64 (dd - 32) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1] at e1 hs
  rw [a2] at e1
  rw [a3] at hs
  rw [hs, show memRegion (r - 48#64) 16 = _ from e1, a4]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))) (Entails.of_eq ?_)
  ac_rfl

section
variable {r b q ra' ra v1 v2 v3 v4 v5 : BitVec 64} {dd : Nat} {R : SepProp}

theorem up3 (h : 32 ≤ dd) (hd : dd < 2 ^ 64) (hr : r = b + 24#64) (hq : q = b - 8#64) (A : SepProp) :
    (q ↦₆₄ ra') ∗ memRegion (q - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (A ∗ (((b + 24#64) ↦₆₄ ra) ∗ ((b + 16#64) ↦₆₄ v1) ∗ ((b + 8#64) ↦₆₄ v2) ∗ (b ↦₆₄ v3) ∗ R)) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ (A ∗ R) := by
  have hb : b = r - 24#64 := by rw [hr, BitVec.add_sub_cancel]
  subst hb
  have e0 : r - 24#64 + 24#64 = r := by bv_omega
  have e1 : r - 24#64 + 16#64 = r - 8#64 := by bv_omega
  have e2 : r - 24#64 + 8#64 = r - 16#64 := by bv_omega
  have e3 : r - 24#64 - 8#64 = r - 32#64 := by bv_omega
  rw [hq, e0, e1, e2, e3]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (area_words3 (v1 := v1) (v2 := v2) (v3 := v3) (v4 := ra') h hd)))
  ac_rfl

theorem up3' (h : 32 ≤ dd) (hd : dd < 2 ^ 64) (hr : r = b) (hq : q = b - 24#64 - 8#64) (A : SepProp) :
    (q ↦₆₄ ra') ∗ memRegion (q - BitVec.ofNat 64 (dd - 32)) (dd - 32) ∗ (A ∗ (((b - 24#64) ↦₆₄ v3) ∗ ((b - 16#64) ↦₆₄ v2) ∗ ((b - 8#64) ↦₆₄ v1) ∗ (b ↦₆₄ ra) ∗ R)) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ (A ∗ R) := by
  subst hr
  have e3 : r - 24#64 - 8#64 = r - 32#64 := by bv_omega
  rw [hq, e3]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (area_words3 (v1 := v1) (v2 := v2) (v3 := v3) (v4 := ra') h hd)))
  ac_rfl

theorem up5 (h : 48 ≤ dd) (hd : dd < 2 ^ 64) (hr : r = b + 40#64) (hq : q = b - 8#64) (A : SepProp) :
    (q ↦₆₄ ra') ∗ memRegion (q - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗
        (A ∗ (((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5) ∗ R)) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ (A ∗ R) := by
  have hb : b = r - 40#64 := by rw [hr, BitVec.add_sub_cancel]
  subst hb
  have e0 : r - 40#64 + 40#64 = r := by bv_omega
  have e1 : r - 40#64 + 32#64 = r - 8#64 := by bv_omega
  have e2 : r - 40#64 + 24#64 = r - 16#64 := by bv_omega
  have e3 : r - 40#64 + 16#64 = r - 24#64 := by bv_omega
  have e4 : r - 40#64 + 8#64 = r - 32#64 := by bv_omega
  have e5 : r - 40#64 - 8#64 = r - 48#64 := by bv_omega
  rw [hq, e0, e1, e2, e3, e4, e5]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (area_words5 (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := ra') h hd)))
  ac_rfl

theorem up5' (h : 48 ≤ dd) (hd : dd < 2 ^ 64) (hr : r = b + 16#64) (hq : q = b - 24#64 - 8#64) (A : SepProp) :
    (q ↦₆₄ ra') ∗ memRegion (q - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗
        (A ∗ (((b - 24#64) ↦₆₄ v5) ∗ ((b - 16#64) ↦₆₄ v4) ∗ ((b - 8#64) ↦₆₄ v3) ∗ ((b + 16#64) ↦₆₄ ra) ∗ ((b + 8#64) ↦₆₄ v1) ∗ (b ↦₆₄ v2) ∗ R)) ⊢
      (r ↦₆₄ ra) ∗ memRegion (r - BitVec.ofNat 64 dd) dd ∗ (A ∗ R) := by
  have hb : b = r - 16#64 := by rw [hr, BitVec.add_sub_cancel]
  subst hb
  have e0 : r - 16#64 + 16#64 = r := by bv_omega
  have e1 : r - 16#64 + 8#64 = r - 8#64 := by bv_omega
  have e3 : r - 16#64 - 8#64 = r - 24#64 := by bv_omega
  have e4 : r - 16#64 - 16#64 = r - 32#64 := by bv_omega
  have e5 : r - 16#64 - 24#64 = r - 40#64 := by bv_omega
  have e6 : r - 40#64 - 8#64 = r - 48#64 := by bv_omega
  rw [hq, e0, e1, e3, e4, e5, e6]
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_left (area_words5 (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := ra') h hd)))
  ac_rfl

end

/-! ## The call -/

variable {α : Type} [XHost]

end ConLecheX86.F2.Prove.Walk.Whole
