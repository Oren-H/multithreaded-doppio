import ConLecheX86.Prove.F11.CrestCanonCuts
import ConLecheX86.Prove.F11.CrestCanonInst
import ConLecheX86.Prove.F11.CrestCanonFin

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Crest.NestCr

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Crest

variable [XHost]

/-! ## The key map's record, opened -/

/-- The pure facts of an owned key-map record (`Rfv.FvOwn`'s `keyMap` arm). -/
def FvK (M : BitVec 64) (ds holes : List Handle) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 ∧ mw.getD 0 0#64 = 1#64 ∧ (mw.getD 2 0#64).toNat = ds.length ∧
    (mw.getD 4 0#64).toNat = holes.length ∧ RdOK M 40

/-- Its cells. -/
def FvP (M : BitVec 64) (ds holes : List Handle) (mw : List (BitVec 64)) : SepProp :=
  (M ↦₆₄* mw) ∗ HsRO (mw.getD 1 0#64) ds ∗ HsRO (mw.getD 3 0#64) holes

theorem fv_open (M : BitVec 64) (ds holes : List Handle) :
    Rfv.FvOwn M (.keyMap ds holes) = ∃∗ mw : List (BitVec 64), ⌜FvK M ds holes mw⌝ ∗ FvP M ds holes mw := rfl

theorem fv_close {M : BitVec 64} {ds holes : List Handle} {mw : List (BitVec 64)} (h : FvK M ds holes mw) :
    FvP M ds holes mw ⊢ Rfv.FvOwn M (.keyMap ds holes) := by
  rw [fv_open]
  exact Entails.sepExists_right mw (SepProp.pure_intro h)

theorem wpS_open_fv {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A K W I H L R : SepProp} {M M' : BitVec 64} {ds holes : List Handle} (hM : M' = M)
    (h : ∀ mw, FvK M' ds holes mw →
      wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ (H ∗ FvP M' ds holes mw) ∗ L) ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ (H ∗ Rfv.FvOwn M (.keyMap ds holes)) ∗ L) ∗ R))) := by
  subst hM
  intro m hm
  rw [fv_open] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨mw, hm⟩ := sat_ex hm
  rw [sepConj_pure_left_comm H, sepConj_assoc ⌜_⌝ _ L, sepConj_pure_left_comm I, sepConj_pure_left_comm W,
    sepConj_pure_left_comm K, sepConj_assoc ⌜_⌝ _ R, sepConj_pure_left_comm A] at hm
  obtain ⟨hk, hm⟩ := InstPis.sat_pure hm
  exact h mw hk m hm

variable (T : TierI)

/-! ## The cuts -/

/-! ## The entry -/

/-! ## The function -/

end ConLecheX86.Prove.F11.Crest.NestCr

namespace ConLecheX86.Prove.F11.Crest

open ConLecheX86.Prove.F11.Nest (nccC ncrC)

end ConLecheX86.Prove.F11.Crest
