import ConLecheX86.Prove.F11.G4.P4MajorsCode
import ConLecheX86.Prove.F11.G4.P4MajorsModel
import ConLecheX86.Prove.F11.G4.P4MajorsRes
import ConLecheX86.Prove.F11.G4.P4MajorsSegs
import ConLecheX86.Prove.F11.G4.P4Expect
import ConLecheX86.Prove.F11.G4.P4Spec
import ConLecheX86.Prove.F11.Nest.WEForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.OffCycle
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4.P4.MajorsCode (code code_eq_text)

/-! ## The frame: 4 pushes and 56 bytes -/

theorem frame11 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 56#64) 24 ∗ (memRegion (r - 64#64) 8 ∗ (memRegion (r - 72#64) 8 ∗ (memRegion (r - 80#64) 8 ∗
      (memRegion (r - 88#64) 8 ∗ memRegion lo ((r - 88#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  have t1 : r.toNat - 8 = (r - 8#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t2 : (r - 8#64).toNat - 8 = (r - 16#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t3 : (r - 16#64).toNat - 8 = (r - 24#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t4 : (r - 24#64).toNat - 8 = (r - 32#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t5 : (r - 32#64).toNat - 24 = (r - 56#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t6 : (r - 56#64).toNat - 8 = (r - 64#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t7 : (r - 64#64).toNat - 8 = (r - 72#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t8 : (r - 72#64).toNat - 8 = (r - 80#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t9 : (r - 80#64).toNat - 8 = (r - 88#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a4 : r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a5 : r - 32#64 - BitVec.ofNat 64 24 = r - 56#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a6 : r - 56#64 - BitVec.ofNat 64 8 = r - 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a7 : r - 64#64 - BitVec.ofNat 64 8 = r - 72#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a8 : r - 72#64 - BitVec.ofNat 64 8 = r - 80#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a9 : r - 80#64 - BitVec.ofNat 64 8 = r - 88#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have s1 := memRegion_split_below (lo := lo) (r := r) (n := 8) (by omega)
  have s2 := memRegion_split_below (lo := lo) (r := r - 8#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s3 := memRegion_split_below (lo := lo) (r := r - 16#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s4 := memRegion_split_below (lo := lo) (r := r - 24#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s5 := memRegion_split_below (lo := lo) (r := r - 32#64) (n := 24) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s6 := memRegion_split_below (lo := lo) (r := r - 56#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s7 := memRegion_split_below (lo := lo) (r := r - 64#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s8 := memRegion_split_below (lo := lo) (r := r - 72#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have s9 := memRegion_split_below (lo := lo) (r := r - 80#64) (n := 8) (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [s1, t1, s2, t2, s3, t3, s4, t4, s5, t5, s6, t6, s7, t7, s8, t8, s9, t9, a2, a3, a4, a5, a6, a7, a8, a9]

/-! ## The cuts -/

variable [XHost] (T : TierI) (L : Leaf.EnvLink T.V)

omit [XHost] in
theorem addr88 (r : BitVec 64) : r - 88#64 + 88#64 = r ∧ r - 88#64 + 80#64 = r - 8#64 ∧
    r - 88#64 + 72#64 = r - 16#64 ∧ r - 88#64 + 64#64 = r - 24#64 ∧ r - 88#64 + 56#64 = r - 32#64 ∧
    r - 88#64 + 32#64 = r - 56#64 ∧ r - 88#64 + 24#64 = r - 64#64 ∧ r - 88#64 + 16#64 = r - 72#64 ∧
    r - 88#64 + 8#64 = r - 80#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

omit [XHost] in
theorem word_u32 {w : BitVec 32} {n : Nat} (h : w.toNat = n) : BitVec.setWidth 64 w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide)),
    Nat.mod_eq_of_lt (h ▸ Nat.lt_trans w.isLt (by decide)), h]

omit [XHost] in
theorem word_of_toNat {w : BitVec 64} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

omit [XHost] in
theorem anyAbs {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

end ConLecheX86.Prove.F11.G4.P4
