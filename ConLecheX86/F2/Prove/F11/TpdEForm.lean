import ConLecheX86.F2.Prove.F11.TpdForm
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)

variable (T : TierI) [XHost]

/-- **The cut table keeping the environment image**: `cuts`, with `g.x.env = a.x.env` at every cut but the entry. -/
def cutsE (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_target_params_defeq"
    | .loop _ => "ib_target_params_defeq__loop"
    | .mid _ 0 _ => "ib_target_params_defeq__c1"
    | .mid _ 1 _ => "ib_target_params_defeq__c2"
    | .mid _ 2 _ => "ib_target_params_defeq__c3"
    | .cut4 _ => "ib_target_params_defeq__c4"
    | .cut6 _ _ _ => "ib_target_params_defeq__c6"
    | .next _ => "ib_target_params_defeq__next"
    | .exitE _ => "ib_target_params_defeq__end"
    | .exitF _ => "ib_target_params_defeq__false"
    | .ret _ _ => "ib_target_params_defeq__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (tpdC T nd).args a s ∧ (tpdC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g ∧ g.x.env = a.x.env
    | .mid g j k => fun s => (PairRegs T nd a t s g k ∧ k = midRest T a.a a.fe g.i j) ∧ g.x.env = a.x.env
    | .cut4 g => fun s => PairRegs T nd a t s g (tpdRestAt T a.a a.fe g.i) ∧ g.x.env = a.x.env
    | .cut6 g aH bH => fun s => (PairRegs T nd a t s g (restCmp T a.a a.fe g.i aH bH) ∧
        s.regs.rax.toBitVec.toNat = (bH : Nat) ∧ LiveE g.σ.store aH ∧ LiveE g.σ.store bH) ∧ g.x.env = a.x.env
    | .next g => fun s => NextRegs T nd a t s g ∧ g.x.env = a.x.env
    | .exitE g => fun s => EndRegs T nd a t s g ∧ g.x.env = a.x.env
    | .exitF g => fun s => AnsRegs T nd a t s g false ∧ g.x.env = a.x.env
    | .ret g v => fun s => (AnsRegs T nd a t s g v ∧ s.regs.rax.toBitVec.toNat = v.toNat) ∧ g.x.env = a.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((tpdC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .mid g _ _ => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .cut4 g => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .cut6 g aH _ => fun s => SepProp.Satisfies (CutMem6 T a R ra t g s.regs.rsp.toBitVec aH)
    | .next g => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .exitE g => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .exitF g => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
    | .ret g _ => fun s => SepProp.Satisfies (CutMem T a R ra t g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => 8 * (nmin a.a - g.i) + 7
    | .mid g j _ => fun _ => 8 * (nmin a.a - g.i) + (6 - j.val)
    | .cut4 g => fun _ => 8 * (nmin a.a - g.i) + 3
    | .cut6 g _ _ => fun _ => 8 * (nmin a.a - g.i) + 2
    | .next g => fun _ => 8 * (nmin a.a - g.i) + 9
    | .exitE _ => fun _ => 3
    | .exitF _ => fun _ => 2
    | .ret _ _ => fun _ => 1

end
end ConLecheX86.F2.Prove.F11.PartTpd
