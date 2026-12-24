import ConLecheX86.Hand.Prove.Kept.XSeen

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Kept

namespace ConLecheX86.Hand.Prove.Kept.AsksSeen

structure Args extends XSeen.Args where
  n : BitVec 64

def moved (x : XSeen.Args) : Bool :=
  if ConLecheX86.F2.Prove.Kept.nres x.us x.h then false
  else if x.t.slot (x.t.stop x.h) ≠ 0#64 then decide (x.t.recAt (hi32 (x.t.slot (x.t.stop x.h))) 7 ≠ 1)
  else decide (x.t.count < x.t.limit ∧ x.t.top < x.t.rlim)

def count (b : Bool) (n : BitVec 64) : BitVec 64 := if b then n + 1#64 else n

def asC [XHost] : Contract Args where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec x.t) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ x.n)
  args x t := XSeen.xsC.args x.toArgs t
  post x t s := ⌜s.regs.rax.toBitVec.toNat = XSeen.ans x.toArgs⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec (XSeen.after x.toArgs)) ∗ ((t.regs.r14.toBitVec + 3768#64) ↦₆₄ count (moved x.toArgs) x.n))
  acc x t := XSeen.xsC.acc x.toArgs t

end ConLecheX86.Hand.Prove.Kept.AsksSeen
