import ConLecheX86.F2.Prove.F9.ClCheckCapRetopGaps
import ConLecheX86.F2.Prove.F9.FlushInstW
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.Prove.F9.ClCheckCapLiveRetop
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Flush.TiledS2Flush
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
import ConLecheX86.F2.Prove.F9.DeclStepInl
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
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open_if_ns ConLecheX86.F2.Model
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG RecLiveW RecHandlesW LiveW LiveN LiveE)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## 2. Liveness at the retopped state -/

section Live
variable {L2 : Lim2} {σ : St L2}

theorem liveW_retop (A : Nat) (hwf : σ.core.store.WF) {h : Handle} (H : LiveW σ h) : LiveW (retopSt A σ) h := by
  unfold LiveW at H ⊢
  dsimp only [retopSt, St.rs]
  rw [ConLecheX86.Link.retop_node? hwf]
  exact H

theorem liveN_retop (A : Nat) (hwf : σ.core.store.WF) {h : Handle} (H : LiveN σ h) : LiveN (retopSt A σ) h := by
  unfold LiveN at H ⊢
  obtain ⟨h1, v, hv⟩ := H
  refine ⟨liveW_retop A hwf h1, v, ?_⟩
  dsimp only [retopSt, St.rs]
  rw [ConLecheX86.Link.retop_node? hwf]
  exact hv

theorem liveE_retop (A : Nat) (hwf : σ.core.store.WF) {h : Handle} (H : LiveE σ h) : LiveE (retopSt A σ) h := by
  unfold LiveE at H ⊢
  obtain ⟨h1, h2⟩ := H
  refine ⟨liveW_retop A hwf h1, ?_⟩
  dsimp only [retopSt, St.rs]
  rw [ConLecheX86.Link.retop_decodeE hwf]
  exact h2

theorem recHandlesW_retop (A : Nat) (hwf : σ.core.store.WF) :
    ∀ {r : DeclH}, RecHandlesW σ r → RecHandlesW (retopSt A σ) r
  | .defnDecl _ _ _, ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨liveN_retop A hwf h1, liveE_retop A hwf h2⟩, liveE_retop A hwf h3⟩
  | .thmDecl _ _, ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨liveN_retop A hwf h1, liveE_retop A hwf h2⟩, liveE_retop A hwf h3⟩
  | .opaqueDecl _ _, ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨liveN_retop A hwf h1, liveE_retop A hwf h2⟩, liveE_retop A hwf h3⟩
  | .axiomDecl _, ⟨h1, h2⟩ => ⟨liveN_retop A hwf h1, liveE_retop A hwf h2⟩
  | .quotDecl _ _, ⟨h1, h2⟩ => ⟨liveN_retop A hwf h1, liveE_retop A hwf h2⟩
  | .indDecl _ _, _ => trivial

/-- **A live record stays live at the retopped state.** -/
theorem recLiveW_retop (A : Nat) (hwf : σ.core.store.WF) {r : DeclH} (h : RecLiveW σ r) :
    RecLiveW (retopSt A σ) r := by
  unfold RecLiveW at h ⊢
  obtain ⟨hd, hh⟩ := h
  refine ⟨?_, recHandlesW_retop A hwf hh⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hd
  dsimp only [retopSt, St.rs]
  rw [ConLecheX86.Prove.F9.FlushInst.decD_kept (decKept_retop hwf _ _ (fun _ => true))
    (fun _ _ => rfl) hD]
  rfl

end Live

/-! ## 3. The cap words' view at the tied outer part, and `LiveRetop` -/

section
variable [XHost]

/-- **The flush interface's cap words at the tied outer part**: the cap ghost's promotion top and scratch base. -/
def capViewCM {L2 : Lim2} (F11 Front : Outer L2) (M : LMap) (Ln : Nat) :
    F2.Prove.F9.FlushInst.CapView (F2.Compose.OuterCap.theOuterCM F11 Front M Ln) where
  pt o := o.2.promoTop.toNat
  sb o := o.2.scrBase.toNat
  pt_grows _ _ _ _ h :=
    congrArg (fun c : ConLecheX86.Compose.OuterCap.CapG => c.promoTop.toNat)
      (F2.Compose.OuterCap.theOuterCM_grows.mp h).2
  sb_grows _ _ _ _ h :=
    congrArg (fun c : ConLecheX86.Compose.OuterCap.CapG => c.scrBase.toNat)
      (F2.Compose.OuterCap.theOuterCM_grows.mp h).2
  pl o := o.2.promoLimit.toNat
  pl_grows _ _ _ _ h :=
    congrArg (fun c : ConLecheX86.Compose.OuterCap.CapG => c.promoLimit.toNat)
      (F2.Compose.OuterCap.theOuterCM_grows.mp h).2
  es o := o.2.envScan
  es_grows _ _ _ _ h :=
    congrArg (fun c : ConLecheX86.Compose.OuterCap.CapG => c.envScan)
      (F2.Compose.OuterCap.theOuterCM_grows.mp h).2
  ae o := o.2.arenaEnd.toNat
  ae_grows _ _ _ _ h :=
    congrArg (fun c : ConLecheX86.Compose.OuterCap.CapG => c.arenaEnd.toNat)
      (F2.Compose.OuterCap.theOuterCM_grows.mp h).2

theorem movedGV_promoTop {L2 : Lim2} (F11 Front : Outer L2) (M : LMap) (Ln : Nat)
    (g : DG (F2.Compose.OuterCap.theOuterCM F11 Front M Ln)) (ws' : List (BitVec 32)) (t' : Nat)
    (ptF2 pl sb sm : BitVec 64) : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).o.2.promoTop = ptF2 := rfl

end

end ConLecheX86.F2.Prove.F9.ClCheckCap

/-! Axiom prints. -/
