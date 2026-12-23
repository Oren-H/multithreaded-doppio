import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Nat.MakeCode
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Pilot.Words
import X86WP.Loop.Tactic
import X86WP.Rules.Gap.Stack

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Make

open ConLecheX86

theorem limbVal_eq (ls : List (BitVec 64)) : limbVal ls = natOfWords ls := by
  induction ls with
  | nil => rfl
  | cons w ws ih => simp only [limbVal, natOfWords, ih]

variable [XHost]

omit [XHost] in
/-- The grant of `dg + 16` bytes below the entry `rsp` `r`: the pad word, the call's return slot, the callee's
grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by omega) hd, show dg + 16 - 8 = dg + 8 by omega]
  have hr := r.isLt
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by omega) (by omega), show dg + 8 - 8 = dg by omega]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hb, hc]

/-- The callee's stack facts at the call (`rsp = r - 8`), from the entry's. -/
theorem stk_call {r : BitVec 64} {dg : Nat}
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 16)) (dg + 24)) : StackAt dg (r - 8#64 - 8#64) := by
  have hr := r.isLt
  have e : r - 8#64 - 8#64 - BitVec.ofNat 64 dg = r - BitVec.ofNat 64 (dg + 16) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hw : X86WP.WrOK (r - 8#64 - 8#64 - BitVec.ofNat 64 dg) (dg + 8) := by
    rw [e]; exact hW.within (by simp)
  exact ⟨X86WP.RdOK.of_wr hw, hw⟩

omit [XHost] in
theorem any_base {A R : SepProp} : A ∗ R ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

end ConLecheX86.Prove.Nat.Make
