import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M3c.Defeq
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.F5.Spine
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.EtaCert

/-! ## The model's runs -/

section ModelRuns

variable {k : KnotH}

end ModelRuns

theorem tag_lt (e : NodeE) : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]

/-! ## The cut table -/

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

syntax "xcallE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallE $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F7.EtaCert
