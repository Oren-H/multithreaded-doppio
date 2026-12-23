import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.M4b.Positivity
import ConLecheX86.Prove.F11.RoomRegain
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3SpecSF

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P3
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G2

variable [XHost]

/-! ## `ib_class_seeds` -/

/-- **`ib_replace_apps` with its exit fact**: the environment image is not
changed. -/
def replaceAppsEC (T : TierI) (nd : Nat) : Contract (IArgs T RaA) :=
  ibEC T { regs := RaA.regs, res := resH, xcells := fun x => HsRO x.pA x.names, need := nd }
    (fun x _ => @replaceAppsF2 RState T.I x.names x.us 0 x.n x.e) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

/-- **`ib_replace_fvars` with its exit fact**: the environment image is not
changed. -/
def replaceFVarsEC (T : TierI) (nd : Nat) : Contract (IArgs T RfA) :=
  ibEC T { regs := RfA.regs, res := resH, xcells := fun x => FvmRO x.mA x.mws x.f, need := nd }
    (fun x _ => @replaceFVarsF2 RState T.I x.f x.e) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

namespace ClassSeeds

/-- The model: `classSeeds`. -/
noncomputable def model (T : TierI) (a : ConLecheX86.Prove.F11.G4.P3.ClassSeeds.Args) (_ : EnvV) : RM (List (NestKey × Nat)) :=
  @classSeedsF2 RState T.I a.ctx a.holes a.ms

/-- **The contract of `ib_class_seeds` with the strong exit fact**: the environment image is not changed. -/
noncomputable def seedsEqC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P3.ClassSeeds.Args) :=
  ibEC T (ConLecheX86.Prove.F11.G4.P3.ClassSeeds.sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

/-- **The contract of `ib_class_seeds`**: the keep of the environment prefix at the view's link `L`. -/
noncomputable def seedsC (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) :
    Contract (IArgs T ConLecheX86.Prove.F11.G4.P3.ClassSeeds.Args) :=
  ibEC T (ConLecheX86.Prove.F11.G4.P3.ClassSeeds.sig nd) (model T) (fun _ => True) (fun a _ _ x' => Nest.EnvPfxKeep (L.img a.x.env) (L.img x'.env))

/-- The strong exit fact gives the keep. -/
theorem seedsC_of_eq (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {f : Int64} (h : (seedsEqC T nd).Meets 0 f) :
    (seedsC T L nd).Meets 0 f :=
  ConLecheX86.F2.Prove.F11.ibEC.meets_mono T h fun _ _ _ _ he => Nest.EnvPfxKeep.of_eq (congrArg L.img he)

end ClassSeeds

/-! ## `ib_class_fe_r` -/

namespace ClassFeR

def model (T : TierI) (a : ConLecheX86.Prove.F11.G4.P3.ClassFeR.Args) (fe : EnvV) : RM (List (Handle × Option CInfoH)) := do
  @bumpLGenN RState T.I (classFeR a.p a.cvGs a.recCls fe).2.length
  pure (classFeR a.p a.cvGs a.recCls fe).2

def feRC (T : TierI) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P3.ClassFeR.Args) :=
  ibC T (ConLecheX86.Prove.F11.G4.P3.ClassFeR.sig nd) (model T)

end ClassFeR

end ConLecheX86.F2.Prove.F11.G4.P3
