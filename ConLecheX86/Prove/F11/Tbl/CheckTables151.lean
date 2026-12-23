import ConLecheX86.Prove.F11.Tbl.CheckTablesTail81Sat
import ConLecheX86.Prove.F11.G2.AbsSorts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Tbl.CheckTables151

open ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTablesTail81

variable [XHost] (T : TierI)

omit [XHost] in
/-- `sete %cl` after `testl $256`: the byte written to the flag cell is nonzero only when the bit was clear. -/
theorem flag0 {cb : Bool} (h : BitVec.setWidth 32 ((0#64).replaceLow (BitVec.ofNat 8 cb.toNat)) ≠ 0#32) :
    cb = true := by
  cases cb
  · exact absurd (by first | rfl | decide | simp [BitVec.replaceLow]) h
  · rfl

omit [XHost] in
/-- A 32-bit store into the low half of a word, read back. -/
theorem lo32_putW (x : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (putW x 0 Width.W32 v) = v := by
  have h := lo_putW x v
  rwa [BitVec.ushiftRight_zero] at h

/-- Absorb a give-up heap's leading conjuncts into `anyHeap` until the goal's own frame is reached. -/
macro "xdropk " h:term : tactic => `(tactic|
  (have hdk := $h
   repeat (first | exact hdk | (replace hdk := any_absorb hdk))))

/-! ## The theorem -/

end ConLecheX86.Prove.F11.Tbl.CheckTables151
