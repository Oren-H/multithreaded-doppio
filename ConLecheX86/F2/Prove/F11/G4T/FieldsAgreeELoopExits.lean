import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeERun
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

/-- **The strip exit, not an fvar**, for `fieldsAgreeEC`: field `g.i` recursive (`ct`, `cn`), its fvs cell `fv`,
the tag byte of `fv` not `2`, `rsi` = `fv`. -/
def StripExitNFE (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List (BitVec 32)) (g : FG T)
    (s : MachineData) (M : DataMem → Prop) (fv ct cn : Nat),
    FRegs T a t s g.i → FOk T a g → FFix T nd a t vs → g.x.env = a.x.env → g.i < a.a.fvs.length →
    a.a.kinds[g.i]? = some (.recursive ct cn) → a.a.fvs[g.i]? = some fv →
    s.regs.rbp.toBitVec.toNat = ct → s.regs.r13.toBitVec.toNat = cn → s.regs.rsi.toBitVec.toNat = fv →
    (BitVec.setWidth 8 (g.x.img.us.getD fv 0#32) == 2#8) = false →
    (∀ m, M m → (fcutsE T nd a R ra t).mem (.loop vs g) s m) →
    ExitS (fun a' s' => Runs a' s' ((fcutsE T nd a R ra t).Tgt ((fieldsAgreeEC T nd).Outcome 0 a R ra t)
      ((a.a.fvs.length - g.i) * 2 ^ 34))) (Kraken.Labels.label! "ib_class_fields_agree__strip") s M

def StripExitFVE (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List (BitVec 32)) (g : FG T)
    (s : MachineData) (M : DataMem → Prop) (fv ct cn : Nat),
    FRegs T a t s g.i → FOk T a g → FFix T nd a t vs → g.x.env = a.x.env → g.i < a.a.fvs.length →
    a.a.kinds[g.i]? = some (.recursive ct cn) → a.a.fvs[g.i]? = some fv →
    s.regs.rbp.toBitVec.toNat = ct → s.regs.r13.toBitVec.toNat = cn →
    s.regs.rsi.toBitVec = BitVec.setWidth 64 (g.x.img.us.getD (fv + 3) 0#32) →
    BitVec.setWidth 8 (g.x.img.us.getD fv 0#32) = 2#8 →
    (∀ m, M m → (fcutsE T nd a R ra t).mem (.loop vs g) s m) →
    ExitS (fun a' s' => Runs a' s' ((fcutsE T nd a R ra t).Tgt ((fieldsAgreeEC T nd).Outcome 0 a R ra t)
      ((a.a.fvs.length - g.i) * 2 ^ 34))) (Kraken.Labels.label! "ib_class_fields_agree__strip") s M

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
