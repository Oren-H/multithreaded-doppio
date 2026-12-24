import ConLecheX86.F2.Compose.TopBOf
import ConLecheX86.F2.Compose.HostT2
import ConLecheX86.F2.Compose.LinkParse
import ConLecheX86.F2.Entries.FoldLink
import ConLecheX86.F2.Compose.SupplyF2MI
import ConLecheX86.F2.Walk.Parse
import ConLecheX86.F2.Walk.Fold
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.Top
import ConLecheX86.Hand.Own.Weak
import ConLecheX86.Hand.Own.PinCells
import ConLecheX86.F2.Again.WalkText
import ConLecheX86.F2.Walk.ParseText
import ConLecheX86.F2.Compose.SketchB2Text
import ConLecheX86.F2.Compose.FrPost.AreasSupply
import ConLecheX86.F2.Again.ExitsText

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Compose.B (C R RO2 tail_placed goalParse_mono htbl_f2 htrd_f2 htbl2_of_htbl)

namespace ConLecheX86.F2.Compose.C

noncomputable def exitsAtB [XHost] [HostOf C R] : ConLecheX86.F2.Again.ExitsAt :=
  ⟨_, _, _, _,
    Classical.choose_spec (HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Compose.B.f2_cl_reject_infix),
    Classical.choose_spec (HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Compose.B.f2_cl_decline_infix),
    Classical.choose_spec (HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Again.exhausted_infix),
    Classical.choose_spec (HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Again.leave_infix)⟩

def ConclS (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1) : Prop :=
  ∀ [Host] (k0 k1 : Nat), Code C k0 → Code R k1 →
    (∀ (a : CallArgs) (t : MachineData),
      @GoalParse (ConLecheX86.Engine.xhostOf C R k0 k1 a t) C R k0 k1 (fun a' =>
        SupportedIn (RegionCell C R k0 k1 a') (@JAC S k0 k1 (ConLecheX86.Engine.xhostOf C R k0 k1 a t) a'))) ∧
    (∀ (a : CallArgs) (t : MachineData) (m : Mem 64) (w : List (BitVec 8)),
      (SupportedIn (RegionCell C R k0 k1 a)
          (@JAC S k0 k1 (ConLecheX86.Engine.xhostOf C R k0 k1 a t) a) ∗ anyHeap).Satisfies m →
      WorkBytes m a w →
      (pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage C R k0 k1 ∗ anyHeap).Satisfies m →
      InvOfH C R k0 k1 (JAC S k0 k1) a w) ∧
    (∀ (a : CallArgs) (t : MachineData),
      @GoalFold (foldHost C R k0 k1 a t) C R k0 k1 (InvOfH C R k0 k1 (JAC S k0 k1)))

theorem sketchS (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hParse : ParseWalkF2) (hretry : ConLecheX86.F2.Again.RetryS S)
    (hT : ∀ [Host] (k0 k1 : Nat) (a : CallArgs), HostTransferS C R k0 k1 (JAC S k0 k1) a) :
    ConclS S := by
  unfold ConclS
  intro _ k0 k1 hc hr
  refine ⟨fun a t => ?_, fun a t m w h1 h2 h3 => ?_, fun a t => ?_⟩
  · letI : XHost := ConLecheX86.Engine.xhostOf C R k0 k1 a t
    haveI : HostOf C R := ConLecheX86.Compose.hostOf_call k0 k1 a t hc hr
    letI := ConLecheX86.F2.Flush.Tiers.firstRun
    obtain ⟨k, hk⟩ := tail_placed
    exact goalParse_mono
      (fun a' => supportedIn_mono (jOfPartsA_in (fun hc hr => S k0 k1 hc hr) hc hr a'))
      (hParse hk k0 k1 hc hr (S k0 k1 hc hr) exitsAtB)
  · exact bridgeS C R k0 k1 _ a _ m w (foldHostOK_first a t) (ConLecheX86.Compose.hostOf_call k0 k1 a t hc hr)
      h1 h2 h3 (hT k0 k1 a)
  · letI : XHost := foldHost C R k0 k1 a t
    haveI : HostOf C R := hostOf_fold a t hc hr
    exact ConLecheX86.F2.Again.foldWalkF2 S hretry k0 k1 hc hr

theorem parseStep_of_conclS (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hC : ConclS S) [Host] (k0 k1 : Nat) (hc : Code C k0) (hr : Code R k1) :
    ConLecheX86.Hand.Own.Weak.ParseStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (ConLecheX86.Hand.Own.Weak.ParseConclIn (fun a w => InvOfH C R k0 k1 (JAC S k0 k1) a w) C R) C R k0 k1 :=
  ConLecheX86.F2.Compose.LinkB.parseStep_of_goal
    (fun a t a' => SupportedIn (RegionCell C R k0 k1 a')
      (@JAC S k0 k1 (ConLecheX86.Engine.xhostOf C R k0 k1 a t) a'))
    (hC k0 k1 hc hr).1 (hC k0 k1 hc hr).2.1

theorem foldSteps_of_conclS (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hC : ConclS S) :
    ∀ [Host] (k0 k1 : Nat), Code C k0 → Code R k1 →
      ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (InvOfH C R k0 k1 (JAC S k0 k1)) (ConLecheX86.Hand.Own.Weak.FoldConclIn ConLecheX86.Hand.Own.Claim.ClaimOwn C R) C R k0 k1 ∧
      ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (InvOfH C R k0 k1 (JAC S k0 k1)) (V2.FoldConclFirst ConLecheX86.Hand.Own.Claim.ClaimOwn C R) C R k0 k1 := by
  intro _ k0 k1 hc hr
  exact ConLecheX86.F2.Entries.FoldLink.foldSteps_of_goalFold (hC k0 k1 hc hr).2.2

end ConLecheX86.F2.Compose.C

namespace ConLecheX86.F2.Compose.TopB

open ConLecheX86.F2.Compose.C (ConclS JAC PartsF2)

theorem twoStepF2_S (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hC : ConclS S) : ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_of_links (fun k0 k1 a w => InvOfH C R k0 k1 (JAC S k0 k1) a w)
    (fun k0 k1 hc hr => ConLecheX86.F2.Compose.C.parseStep_of_conclS S hC k0 k1 hc hr)
    (fun k0 k1 hc hr => (ConLecheX86.F2.Compose.C.foldSteps_of_conclS S hC k0 k1 hc hr).1)

theorem twoStepF2_rec2S
    (S : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 → PartsF2 C R k0 k1)
    (hS : ∀ (k0 k1 : Nat) (X : XHost) (hH : @HostOf C R X) (hc : @Code X.toHost C k0) (hr : @Code X.toHost R k1) (a : CallArgs),
      @ConLecheX86.F2.Entries.JA ConLecheX86.F2.Flush.Tiers.firstRun X C R k0 k1 (@S k0 k1 X hH ConLecheX86.F2.Flush.Tiers.firstRun hc hr) a =
        @ConLecheX86.F2.Compose.FrPost.AreasSupply.JARec2 X ConLecheX86.F2.Compose.SupplyM.TiM a)
    (hretry : ConLecheX86.F2.Again.RetryS S) : ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_S S (ConLecheX86.F2.Compose.C.sketchS S ConLecheX86.F2.Walk.Parse.parseWalkF2 hretry (ConLecheX86.F2.Compose.FrPost.AreasSupply.hT_areas _ S hS))

end ConLecheX86.F2.Compose.TopB
