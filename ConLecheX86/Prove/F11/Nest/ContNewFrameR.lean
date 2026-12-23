import ConLecheX86.Prove.F11.Nest.ContNewDefs
import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.Nest.ContNewRet
import ConLecheX86.Prove.F11.RfvPolicy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (dsClosedC DCArgs walkStackC WSArgs acceptC AGArgs closedM
  resB01 walkStackSig dsClosedSig acceptSig dsClosedKC acceptKC)

section Model

variable {σ : Type} [IndCtx σ]

end Model

variable (T : TierI) [XHost]

/-! ## Moves on the memory assertion -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "sdropF " term : tactic
macro_rules
  | `(tactic| sdropF $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.Prove.F11.Nest.ContNew
