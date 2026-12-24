import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.XGetL
import ConLecheX86.F2.Prove.Kept.KrFarX
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (nres guard_eq)
open ConLecheX86.F2.Prove.Kept.KrFarX

namespace ConLecheX86.Hand.Prove.Kept.XSeen

/-- The ghost values of a call: the arena's units, the X-map image, the key. -/
structure Args where
  us : List (BitVec 32)
  t : XImg
  h : Nat

def ans (x : Args) : Nat :=
  if nres x.us x.h then 2
  else if x.t.slot (x.t.stop x.h) ≠ 0#64 then x.t.recAt (hi32 (x.t.slot (x.t.stop x.h))) 7
  else if x.t.count < x.t.limit ∧ x.t.top < x.t.rlim then 0
  else 2

/-- The X-map after a call: unchanged when the key's bit is set, else slot `7` of the key's record set to `1` (a new
record made first when the key has none and there is room). -/
def after (x : Args) : XImg := if nres x.us x.h then x.t else x.t.putK 7 x.h 1

theorem ans_nres {x : Args} (hn : nres x.us x.h = true) : ans x = 2 := by
  simp only [ans, hn, ↓reduceIte]

theorem ans_hit {x : Args} (hn : nres x.us x.h = false) (hnz : x.t.slot (x.t.stop x.h) ≠ 0#64) :
    ans x = x.t.recAt (hi32 (x.t.slot (x.t.stop x.h))) 7 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, ne_eq, hnz, not_false_eq_true]

theorem ans_new {x : Args} (hn : nres x.us x.h = false) (hz : x.t.slot (x.t.stop x.h) = 0#64)
    (hc : x.t.count < x.t.limit ∧ x.t.top < x.t.rlim) : ans x = 0 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, hc, and_self]

theorem ans_full {x : Args} (hn : nres x.us x.h = false) (hz : x.t.slot (x.t.stop x.h) = 0#64)
    (hc : ¬ (x.t.count < x.t.limit ∧ x.t.top < x.t.rlim)) : ans x = 2 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, hc]

theorem after_nres {x : Args} (hn : nres x.us x.h = true) : after x = x.t := by
  simp only [after, hn, ↓reduceIte]

theorem after_clear {x : Args} (hn : nres x.us x.h = false) : after x = x.t.putK 7 x.h 1 := by
  simp only [after, hn, Bool.false_eq_true, ↓reduceIte]

variable [XHost]

/-- **The contract of `kr_x_seen`** (72 bytes of room: the way out of the first group). The key is below the arena's length in units, which is at most
`2^32`; the arena is only read (its header unit `h`); the X-map and the X-records are written as `after` says. -/
def xsC : Contract Args where
  pre x t := X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec x.t
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < x.us.length ∧ x.us.length ≤ 2 ^ 32 ∧ XOK x.t
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us ∗ XCells t.regs.r14.toBitVec (after x))
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ WrOK t.regs.r14.toBitVec 4096 ∧
    WrOK x.t.mbase (8 * x.t.slots.length) ∧ WrOK x.t.rbase (8 * x.t.recs.length)

end ConLecheX86.Hand.Prove.Kept.XSeen
