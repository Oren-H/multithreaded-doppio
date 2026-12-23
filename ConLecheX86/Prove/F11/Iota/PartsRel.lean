import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.Iota.LpsSeg
import ConLecheX86.Prove.F11.Iota.LpsSeg2
import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86.Prove.F11.G4.P2Lemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.F11.Iota.ListLvlEq (split40 add40_sub8 add40_sub16 add40_sub24 add40_sub32 add40_sub40
  sub40_add40 sub40_add32 sub40_add24 sub40_add16 sub40_add8 toNat_sub_k)
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_r15'
  callEntry_rdi callEntry_rdi' end_any' roomOK_alloc memRegion_words32 words32_memRegion)

namespace ConLecheX86.Prove.F11.Iota.PartsRel

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

/-- A call of an `ibKW` callee: the cases in the order
`hmem h14 h15 hregs hrep htop hlo hneed hroom hw hacc hracc hxacc harea hal hdf hret hend`. -/
syntax "xcallKW " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKW $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Iota.PartsRel
