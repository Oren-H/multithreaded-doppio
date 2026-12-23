import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.Nest.PosFileCode
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.ContKey

open ConLecheX86.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (keyInC KIArgs dsClosedC dsClosedKC dsClosedSig DCArgs closedM resB01)

/-! ## The code: the three blocks of `ib_nest_cont_key` inside the file -/

/-! ## The model's steps -/

/-! ## The frame: four saved registers and 40 slot bytes (72 bytes below the entry `rsp`) -/

variable [XHost]

syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable (T : TierI)

/-! ## The regions -/

end ConLecheX86.Prove.F11.Nest.ContKey
