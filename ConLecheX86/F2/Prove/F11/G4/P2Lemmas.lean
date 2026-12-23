import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P2Lemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P2
open_if_ns ConLecheX86.Prove.F11.G4.P2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P2

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The frame of seven words below the return address -/

/-! ## Opening the memory assertion inside a block -/

section
variable [XHost]

end

/-! ## u32 cells and regions -/

/-! ## The TMAJ of class `t` out of an MS -/

/-! ## A spine's arguments: live, and at most the handle -/

open ConLecheX86.Prove.F5.Spine (numArgsS_app numArgsS_other appArgsAccS_app appArgsAccS_other app_kids)

/-! ## The model's steps of `ClassGen.ihParts` -/

section Model
variable (T : TierI)

theorem ihParts_none {g : ClassGen} {t tele : Nat} {w : Handle} {d : Nat} {σ0 σ1 : RState}
    (h : @openPisAtFvarsFF2 RState T.I tele w d σ0 = .ok (none, σ1)) :
    @ClassGen.ihPartsF2 RState T.I g t tele w d σ0 = .ok (none, σ1) := by
  unfold ClassGen.ihPartsF2
  rw [RM.bind_ok h]; rfl

theorem ihParts_some {g : ClassGen} {t tele : Nat} {w : Handle} {d : Nat} {σ0 σ1 σ2 : RState}
    {xs : List Handle} {leaf : Handle} {args : List Handle}
    (h1 : @openPisAtFvarsFF2 RState T.I tele w d σ0 = .ok (some (xs, leaf), σ1))
    (h2 : @getAppArgs RState T.I coreWalkFuel leaf σ1 = .ok (args, σ2)) :
    @ClassGen.ihPartsF2 RState T.I g t tele w d σ0 = .ok (some (xs, args.drop (ConLecheX86.Prove.F11.G4.P2.nPcAt g t)), σ2) := by
  unfold ClassGen.ihPartsF2
  rw [RM.bind_ok h1]
  dsimp only
  rw [RM.bind_ok h2]; rfl

end Model

/-! ## Regions of the room -/

end ConLecheX86.F2.Prove.F11.G4.P2
