import ConLecheX86.F2.Prove.F11.G4.P4MajorsApp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P4MajorsCode
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.Nest.WEForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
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
import ConLecheX86.Prove.F11.G4.P4Majors
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4.P4Facts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P4

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.P4.MajorsCode (code code_eq_text)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

/-- **The code meets `mjEC T L nd`, given the pin region.** -/
theorem majors_meets_of_pin {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hconst : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (happ : (ConLecheX86.F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hmo : (majorOfCE T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of"))
    (hpin : ∀ (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (p : PG T),
      (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) (.pin p)) :
    (mjEC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_majors") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T L nd x R ra t).runs_label (fun
      | .entry => r_entry T L hk nd x R ra t
      | .key g => r_key T L hk nd hconst x R ra t g
      | .app g j acc => r_app T L hk nd happ hmo x R ra t g j acc
      | .pin p => hpin x R ra t p)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_class_majors` meets `mjEC T L nd`, given the pin region** (the text-level form of the assembly). -/
theorem ib_class_majors_meets_of_pin {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_majors k)
    (nd : Nat)
    (hconst : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (happ : (ConLecheX86.F2.Prove.F7.mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hmo : (majorOfCE T L nd).Meets 0 (Kraken.Labels.label! "ib_target_major_of"))
    (hpin : ∀ (a : IArgs T MjA) (R : SepProp) (ra : Int64) (t : MachineData) (p : PG T),
      (cuts T L nd a R ra t).Region ((mjEC T L nd).Outcome 0 a R ra t) (.pin p)) :
    (mjEC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_majors") :=
  majors_meets_of_pin T L (code_eq_text ▸ hk) nd hconst happ hmo hpin

end ConLecheX86.F2.Prove.F11.G4.P4
