import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Tbl.CheckTablesTail81

open ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151

macro "xdrop81 " h:term : tactic => `(tactic|
  (have hdk81 := ConLecheX86.Prove.F7.any_frame $h
   repeat (first | (with_reducible exact hdk81) | (replace hdk81 := ConLecheX86.Prove.F7.any_absorb hdk81))
   try exact hdk81))

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.Tbl.CheckTablesTail81
