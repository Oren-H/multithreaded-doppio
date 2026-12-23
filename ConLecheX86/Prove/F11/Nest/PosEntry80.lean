import ConLecheX86.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F11.WalkPure

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq u32l)
open ConLecheX86.Prove.F9 (words32RO_splitB)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## Helpers -/

/-- `e80callK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "e80callK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| e80callK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- The register facts of the entry block (zero-extended u32 words, the 64-bit sum of the hole bound): every
`setWidth`, shift and sum written out, then `omega`. -/
macro "e80n" : tactic => `(tactic| (
  (try simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
  simp only [lo32, hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat, NestCtx.hiAt, Nat.reducePow, Nat.pow_zero, Nat.div_one,
    BitVec.ushiftRight_zero, Handle, List.getD_cons_succ, List.getD_cons_zero] at *
  omega))

end ConLecheX86.Prove.F11.Nest.Pos
