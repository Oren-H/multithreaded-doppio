import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpecX
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormX
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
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
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.F2.Prove.F11.G4.Part144.Cbc (Cut cuts)

variable (T : TierI) [XHost] (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

def XTie : Cut T → Prop
  | .entry => True
  | .slot _ => True
  | .canon _ => True
  | .closed _ => True
  | .member g => L.img g.x.env = g.E
  | .count g => L.img g.x.env = g.E

def cutsX (nd : Nat) (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) :=
  { cuts T L nd a R ra t with
    pre := fun i s => (cuts T L nd a R ra t).pre i s ∧ XTie T L i }

@[simp] theorem cutsX_lab (nd a R ra t) : (cutsX T L nd a R ra t).lab = (cuts T L nd a R ra t).lab := rfl

@[simp] theorem cutsX_mem (nd a R ra t) : (cutsX T L nd a R ra t).mem = (cuts T L nd a R ra t).mem := rfl

@[simp] theorem cutsX_meas (nd a R ra t) :
    (cutsX T L nd a R ra t).meas = (cuts T L nd a R ra t).meas := rfl

@[simp] theorem cutsX_pre (nd a R ra t i s) :
    (cutsX T L nd a R ra t).pre i s = ((cuts T L nd a R ra t).pre i s ∧ XTie T L i) := rfl

/-! ## The six obligations and the assembly -/

/-- The post of the X contract at a call: `Contract.Meets`' own outcome. -/
abbrev PostX (nd : Nat) (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  (cbcXC T L (nd + 96)).Outcome 0 a R ra t

/-- **One X region**, at the cut `i`: from every state the X row admits, every run reaches the X
contract's outcome or a cut of the X table with a smaller measure. -/
abbrev RegionX (nd : Nat) (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Cut T) : Prop :=
  (cutsX T L nd a R ra t).Region (PostX T L nd a R ra t) i

theorem cbc_meetsX_of_regions (nd : Nat)
    (hentry : ∀ a R ra t, RegionX T L nd a R ra t .entry)
    (hslot : ∀ a R ra t g, RegionX T L nd a R ra t (.slot g))
    (hcanon : ∀ a R ra t g, RegionX T L nd a R ra t (.canon g))
    (hclosed : ∀ a R ra t g, RegionX T L nd a R ra t (.closed g))
    (hmember : ∀ a R ra t g, RegionX T L nd a R ra t (.member g))
    (hcount : ∀ a R ra t g, RegionX T L nd a R ra t (.count g)) :
    (cbcXC T L (nd + 96)).Meets 0 (Kraken.Labels.label! "ib_check_block_classes") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsX T L nd x R ra t).runs_label
    (fun
      | .entry => hentry x R ra t
      | .slot g => hslot x R ra t g
      | .canon g => hcanon x R ra t g
      | .closed g => hclosed x R ra t g
      | .member g => hmember x R ra t g
      | .count g => hcount x R ra t g)
    .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩, trivial⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.Part262.CbcX
