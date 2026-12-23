import ConLecheX86.Prove.F11.FamForm
import AsmRead
import ConLecheX86.Prove.F11.Leaf.FamKeyModel
import ConLecheX86.Prove.F11.LeafCall
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.Whnf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf.FamKey

open ConLecheX86.Prove.F11.Leaf.FamKeyModel
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt CRecOK ListAt KindAt u32At)

set_option maxHeartbeats 4000000

/-- `xcallX hc with y (frame := f)`: a call to a function in the form `xa (rmC ..) p`. -/
local syntax "xcallX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallX $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## Small facts -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropF " term : tactic
macro_rules
  | `(tactic| xdropF $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## The model, at the tier -/

section Proof

variable [XHost] (T : TierI)

/-! ## The cuts -/

/-! ## The regions -/

end Proof

end ConLecheX86.Prove.F11.Leaf.FamKey
