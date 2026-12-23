import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86Text.F11Nroot1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Lend
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN.Root

open ConLecheX86.Prove.F11.NestN
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOut nsOutR ProgRO OutsCells NFrame FrameCells ncsC ncsSig NCsA)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open X86WP.Loop

/-! ## Read-only views may be held twice -/

/-! ## The NCTX opened -/

/-! ## The root's 136 bytes of stack, word by word -/

/-! ## The records the root hands to `ib_nest_ctors` -/

theorem zx32_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

/-! ## The frame given back -/

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.NestN.Root
