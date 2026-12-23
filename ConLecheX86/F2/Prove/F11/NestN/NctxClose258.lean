import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NctxPre NsCells NsAcc NsRO)
open ConLecheX86.F2.Prove.F11.Nest (ListOut)
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.F2.Prove.F11.NestN.Nctx

set_option autoImplicit false

namespace ConLecheX86.F2.Prove.F11.NestN.NctxClose258
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN

variable [XHost]

/-! ## The four pure facts of `ret_outcome` -/

theorem close_pure {X rt rt0 rt' : BitVec 64} {n : Nat} (hge : rt.toNat ≤ X.toNat)
    (htop : X.toNat + round8 (128 + 12 * n) = rt0.toNat) (hrt : rt0.toNat ≤ rt'.toNat)
    (hwr : WrOK X (128 + 12 * n)) :
    rt.toNat ≤ X.toNat ∧ X.toNat + 128 ≤ rt'.toNat ∧ NsAcc X ∧ WrOK (X + 120#64) 8 := by
  refine ⟨hge, ?_, ?_, hwr.sub 120 8 (by omega)⟩
  · have h128 : 128 ≤ round8 (128 + 12 * n) := by unfold round8; omega
    omega
  · show WrOK (X + 88#64) 32
    exact hwr.sub 88 32 (by omega)

/-! ## The five state words -/

theorem nsCells_empty (C : BitVec 64) :
    ((C + 88#64) ↦₆₄ 0#64) ∗ ((C + 96#64) ↦₆₄ 0#64) ∗ ((C + 104#64) ↦₆₄ 0#64) ∗
        ((C + 112#64) ↦₆₄ 0#64) ⊢ NsCells C ({} : NestState) := by
  rw [NsCells]
  refine Entails.sepExists_right 0#64 (Entails.sepExists_right 0#64
    (Entails.sepExists_right 0#64 (Entails.sepExists_right 0#64 ?_)))
  refine Entails.pure_right (by decide) ?_
  rw [show ({} : NestState).keys.toList.reverse = [] from rfl,
    show ({} : NestState).active = [] from rfl,
    show ({} : NestState).ctorNfs.toList.reverse = [] from rfl,
    show Nest.KChain 0#64 [] = ⌜(0#64 : BitVec 64) = 0#64⌝ from rfl,
    show Nest.NfsChain 0#64 [] = ⌜(0#64 : BitVec 64) = 0#64⌝ from rfl]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
  have hp : ((C + 112#64) ↦₆₄ 0#64) ⊢ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗
      ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ ((C + 112#64) ↦₆₄ 0#64) :=
    Entails.pure_right rfl (Entails.pure_right rfl (Entails.pure_right rfl
      (SepProp.entails_refl _)))
  exact entails_trans hp (by xent)

/-- **The five zero words of the tail into the post's shape**: the four state words become the empty nest
state and `NC_KFLAT` stays the owned cell beside it, with whatever else `F` the goal carries. -/
theorem state_words_close (C : BitVec 64) (F : SepProp) :
    (((C + 88#64) ↦₆₄ 0#64) ∗ ((C + 96#64) ↦₆₄ 0#64) ∗ ((C + 104#64) ↦₆₄ 0#64) ∗
        ((C + 112#64) ↦₆₄ 0#64) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗ F) ⊢
      NsCells C ({} : NestState) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗ F := by
  refine entails_trans (by xent : (((C + 88#64) ↦₆₄ 0#64) ∗ ((C + 96#64) ↦₆₄ 0#64) ∗
      ((C + 104#64) ↦₆₄ 0#64) ∗ ((C + 112#64) ↦₆₄ 0#64) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗ F) ⊢
      (((C + 88#64) ↦₆₄ 0#64) ∗ ((C + 96#64) ↦₆₄ 0#64) ∗ ((C + 104#64) ↦₆₄ 0#64) ∗
        ((C + 112#64) ↦₆₄ 0#64)) ∗ ((C + 120#64) ↦₆₄ 0#64) ∗ F) ?_
  exact sepConj_mono_left (nsCells_empty C)

/-! ## The hole list out of the holes call's answer -/

end ConLecheX86.F2.Prove.F11.NestN.NctxClose258
