import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.LmGetC
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.View
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.TypeGet

variable [XHost]

/-! ## The answer on each path -/

/-! ## Words -/

omit [XHost] in
theorem n_eq {N : Nat} (h : BitVec.ofNat 64 N = 0#64) (hN : N < 2 ^ 64) : N = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at this
  exact this

omit [XHost] in
theorem n_ne {N : Nat} (h : (BitVec.ofNat 64 N == 0#64) = false) : N ≠ 0 := by
  intro h0; rw [h0] at h; exact absurd h (by decide)

/-! ## The region -/

end ConLecheX86.Prove.Kept.TypeGet

namespace ConLecheX86.Prove.Kept.TypeGet

variable [XHost]

end ConLecheX86.Prove.Kept.TypeGet
