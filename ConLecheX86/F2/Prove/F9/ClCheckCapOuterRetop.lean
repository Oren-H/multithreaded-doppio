import ConLecheX86.F2.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterF11
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.Prove.F9.ClCheckCapTierViewM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Store.Store2
import ConLecheX86.Prove.F9.ClCheckCapOuterRetop

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## The fields of the declaration state outside the store -/

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

theorem retopSt_pst {L2 : Lim2} (A : Nat) (σ : St L2) : (retopSt A σ).pst = σ.pst := by simp only [retopSt]
theorem retopSt_pins {L2 : Lim2} (A : Nat) (σ : St L2) : (retopSt A σ).pins = σ.pins := by simp only [retopSt]
theorem retopSt_inl {L2 : Lim2} (A : Nat) (σ : St L2) : (retopSt A σ).inl = σ.inl := by simp only [retopSt]

/-! ## The three parts -/

section
variable [XHost] {L2 : Lim2}

open ConLecheX86.F2.Compose.OuterPins.C16 in
theorem pinsAccP_retopC16 (A : Nat) (σ : St L2) (o : ConLecheX86.Compose.OuterPins.C16.PinsG) : PinsAccP (retopSt A σ) o = PinsAccP σ o := by
  unfold PinsAccP
  rw [retopSt_pst]

open ConLecheX86.F2.Compose.OuterPins.C16 in
theorem pinsPure_retopC16 (A : Nat) {σ : St L2} {o : ConLecheX86.Compose.OuterPins.C16.PinsG} (hwf : σ.core.store.WF2) (h : PinsPure σ o) :
    PinsPure (retopSt A σ) o := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold PinsPure
  rw [retopSt_pst, retopSt_pins, retopSt_inl, retopSt_store, pinsAccP_retopC16]
  exact ⟨h1, h2, h3, h4, pinInv_retop hwf.toWF _ _ h5, h6, inlineOK_retop hwf.toWF _ _ h7, h8⟩

open ConLecheX86.F2.Compose.OuterPins.C16 in
theorem pinsMem_retopC16 (A : Nat) (S : BitVec 64) (σ : St L2) (o : ConLecheX86.Compose.OuterPins.C16.PinsG) :
    PinsMem S (retopSt A σ) o = PinsMem S σ o := by
  unfold PinsMem
  rw [retopSt_pst]

open ConLecheX86.F2.Compose.OuterPins.C16 in
/-- **The capped pins' part is kept by the retop** on a well formed store (`theOuterCM`'s pins' part). -/
theorem pinsCells_retopC16 (A : Nat) (S B : BitVec 64) {σ : St L2} (o : ConLecheX86.Compose.OuterPins.C16.PinsG) (hwf : σ.core.store.WF2) :
    F2.Compose.OuterPins.C16.cells S B σ o ⊢
      F2.Compose.OuterPins.C16.cells S B (retopSt A σ) o := by
  unfold F2.Compose.OuterPins.C16.cells
  rw [pinsMem_retopC16]
  exact pure_elim (fun hP => Entails.pure_right (pinsPure_retopC16 A hwf hP) (entails_refl _))

/-- The front's part does not read the state (stated at two free states). -/
theorem frontCells_any (S B : BitVec 64) (σ σ' : St L2) (P : SepProp) :
    F2.Compose.OuterFront.cells S B σ P = F2.Compose.OuterFront.cells S B σ' P := rfl

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
