import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.NestN (NOA)
open ConLecheX86.F2.Prove.F11.NestN (nestOccKR)
open ConLecheX86.F2.Prove.F11.StreamClosedK (meets_refine_res storeRest)
open ConLecheX86.F2.Compose.Bridge.RfvK (keptOf kept_split walkW keptOK_walk kept_walkLen kept_stamps)

namespace ConLecheX86.F2.Compose.Bridge.NestOccKR
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The knot form with the names list's bound -/

def regsN (σ : RState) (x : NOA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.nA ∧ t.regs.rsi.toBitVec.toNat = x.hs.length ∧ t.regs.rdx.toBitVec.toNat = x.lo ∧
    t.regs.rcx.toBitVec.toNat = x.hi ∧ t.regs.r8.toBitVec.toNat = x.e ∧ LiveE σ.store x.e ∧
    x.hs.length < 2 ^ 60

/-- `nestOccKR T nd` at a register predicate `R`. -/
def nestOccKRR (T : ConLecheX86.F2.Prove.F11.TierI) (R : RState → NOA → MachineData → Prop) (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V NOA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V { regs := R, res := resB, xcells := fun x => HsRO x.nA x.hs, need := nd }
    (fun x _ _ => @nestOcc RState T.I x.hs x.lo x.hi x.e) fuelTop

theorem nestOccKRR_regs (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) : nestOccKRR T NOA.regs nd = nestOccKR T nd := rfl

/-! ## The frame and the memory -/

section Whole

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

end Whole

/-! ## The model -/

omit [XHost] in
/-- **The model's run**: M4b's `nestOcc` at the tier's context returns `noccP` on the store and leaves the state as
it was (`nestOcc_run`). -/
theorem nestOcc_T (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} (hwf : σ.store.WF) (names : List Handle) (lo hi : Nat) {e : Handle}
    (hl : LiveE σ.store e) (h32 : e < 2 ^ 32) :
    @nestOcc RState T.I names lo hi e σ = .ok (noccP σ.store names lo hi e, σ) := by
  have hst : @IndCtx.store RState T.I σ = σ.store := T.store_eq σ
  have r := @nestOcc_run RState T.I σ (by rw [hst]; exact hwf) names lo hi e (by rw [hst]; exact hl) h32
  rw [hst] at r
  exact r

omit [XHost] in
theorem resB_of {s : MachineData} {σ : RState} (b : Bool)
    (h : s.regs.rax.toBitVec = if b = true then 1#64 else 0#64) : resB b σ s := by
  show s.regs.rax.toBitVec.toNat = b.toNat
  rw [h]
  cases b <;> rfl

/-! ## The bridge -/

end ConLecheX86.F2.Compose.Bridge.NestOccKR
