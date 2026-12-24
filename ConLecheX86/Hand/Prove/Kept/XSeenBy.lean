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

namespace ConLecheX86.Hand.Prove.Kept.XSeenBy

/-- The ghost values of a call: the arena's units, the X-map image, the key. -/
structure Args where
  us : List (BitVec 32)
  t : XImg
  h : Nat
  i : Nat

/-- The mark that the asker `i` leaves: the low half of `i + 3`. -/
def mk (i : Nat) : Nat := (i + 3) % 2 ^ 32

def Args.rd (x : Args) (k : Nat) : Nat := x.t.recAt (hi32 (x.t.slot (x.t.stop x.h))) k

/-- **`kr_x_seen_by`'s answer**, see the head. -/
def ans (x : Args) : Nat :=
  if nres x.us x.h then 2
  else if x.t.slot (x.t.stop x.h) ≠ 0#64 then
    if x.rd 0 ≠ 0 then 2 else if x.rd 7 = 0 then 0 else if x.rd 7 = mk x.i then 1 else 2
  else if x.t.count < x.t.limit ∧ x.t.top < x.t.rlim then 0
  else 2

def after (x : Args) : XImg :=
  if nres x.us x.h ∨ (x.t.slot (x.t.stop x.h) ≠ 0#64 ∧ (x.rd 0 ≠ 0 ∨ x.rd 7 ≠ 0)) then x.t else x.t.putK 7 x.h (mk x.i)

theorem ans_nres {x : Args} (hn : nres x.us x.h = true) : ans x = 2 := by
  simp only [ans, hn, ↓reduceIte]

theorem ans_hit {x : Args} (hn : nres x.us x.h = false) (hnz : x.t.slot (x.t.stop x.h) ≠ 0#64) :
    ans x = if x.rd 0 ≠ 0 then 2 else if x.rd 7 = 0 then 0 else if x.rd 7 = mk x.i then 1 else 2 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, ne_eq, hnz, not_false_eq_true]

theorem ans_new {x : Args} (hn : nres x.us x.h = false) (hz : x.t.slot (x.t.stop x.h) = 0#64)
    (hc : x.t.count < x.t.limit ∧ x.t.top < x.t.rlim) : ans x = 0 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, hc, and_self]

theorem ans_full {x : Args} (hn : nres x.us x.h = false) (hz : x.t.slot (x.t.stop x.h) = 0#64)
    (hc : ¬ (x.t.count < x.t.limit ∧ x.t.top < x.t.rlim)) : ans x = 2 := by
  simp only [ans, hn, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, hc]

theorem after_nres {x : Args} (hn : nres x.us x.h = true) : after x = x.t := by
  simp only [after, hn, true_or, ↓reduceIte]

theorem after_empty {x : Args} (hn : nres x.us x.h = false) (hz : x.t.slot (x.t.stop x.h) = 0#64) :
    after x = x.t.putK 7 x.h (mk x.i) := by
  simp only [after, hn, hz, ne_eq, not_true_eq_false, false_and, or_false, Bool.false_eq_true, ↓reduceIte]

theorem after_first {x : Args} (hn : nres x.us x.h = false) (h0 : x.rd 0 = 0) (h7 : x.rd 7 = 0) :
    after x = x.t.putK 7 x.h (mk x.i) := by
  simp only [after, hn, h0, h7, ne_eq, not_true_eq_false, or_false, and_false, Bool.false_eq_true, ↓reduceIte]

theorem after_kept {x : Args} (hnz : x.t.slot (x.t.stop x.h) ≠ 0#64) (h : x.rd 0 ≠ 0 ∨ x.rd 7 ≠ 0) : after x = x.t := by
  simp only [after]
  rw [ite_eq_left (Or.inr ⟨hnz, h⟩)]

/-- `leal 3(%rsi), %r11d`. -/
theorem mark_reg {r : BitVec 64} {i : Nat} (h : r.toNat = i) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (r + 3#64))).toNat = mk i := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h, mk]
  lia

/-- Two 32-bit words whose comparison says 'different' are two numbers. -/
theorem ne_of_beq0 {a b : BitVec 32} (h : (a == b) = false) : a.toNat ≠ b.toNat := fun e => by
  rw [BitVec.eq_of_toNat_eq e, beq_self_eq_true] at h; exact nomatch h

theorem ne0 {a : BitVec 32} (h : (a == 0#32) = false) : a.toNat ≠ 0 := ne_of_beq0 h

theorem eq0 {a : BitVec 32} (h : a = 0#32) : a.toNat = 0 := congrArg BitVec.toNat h

/-- The mark as the 32 bits that are stored. -/
theorem mark32 {r : BitVec 64} {i : Nat} (h : r.toNat = mk i) : BitVec.setWidth 32 r = BitVec.ofNat 32 (mk i) :=
  ConLecheX86.F2.Prove.Kept.XPut.PL.setWidth32_of (by rw [h]; exact Nat.mod_mod _ _)

variable [XHost]

end ConLecheX86.Hand.Prove.Kept.XSeenBy
