import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.TabTail

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Range
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Range

/-- The size mark of a node: the second byte of its first unit. -/
def markOf (us : List (BitVec 32)) (h : Nat) : BitVec 8 := (us.getD h 0#32 >>> 8).setWidth 8

/-- The code's test of the mark, taken. -/
theorem markOf_lt {us : List (BitVec 32)} {h : Nat} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult 240#8 = true) : (markOf us h).toNat < 240 := by
  simpa [markOf, BitVec.ult] using hh

theorem markOf_low {us : List (BitVec 32)} {h : Nat} {c : BitVec 8} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult c = true) (hc : c.toNat ≤ 240) :
    (markOf us h).toNat < 240 := by
  have h1 : (markOf us h).toNat < c.toNat := by simpa [markOf, BitVec.ult] using hh
  exact Nat.lt_of_lt_of_le h1 hc

/-- The code's test of the mark, not taken. -/
theorem markOf_ge {us : List (BitVec 32)} {h : Nat} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult 240#8 = false) : 240 ≤ (markOf us h).toNat := by
  simpa [markOf, BitVec.ult] using hh

/-- The handles of cells. -/
def arrOf (cs : List (BitVec 32)) : Array Handle := (cs.map (fun v => v.toNat)).toArray

theorem size_arrOf (cs : List (BitVec 32)) : (arrOf cs).size = cs.length := by simp [arrOf]

theorem arrOf_append (lows cs : List (BitVec 32)) : arrOf (lows ++ cs) = arrOf lows ++ arrOf cs := by simp [arrOf]

/-- The cells of `lows` under those of the call's values. -/
def lowCells (top : BitVec 64) (lows vs : List (BitVec 32)) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * (lows ++ vs).length)) lows

/-- The cells of both. -/
theorem lowCells_join (top : BitVec 64) (lows vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * (lows ++ vs).length)) (lows ++ vs) =
      (lowCells top lows vs ∗ ConLecheX86.Prove.Store.pointsToWords32 (top - BitVec.ofNat 64 (4 * vs.length)) vs) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, lowCells]
  congr 2
  simp only [List.length_append]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

variable [XHost]

/-! ## The walk of the opened generation -/

/-- What the walk of an opened generation is called on: the whole array. -/
structure Whole {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (top : BitVec 64) : Prop where
  dec : ∃ Al, ArgsDec x.st (arrOf (lows ++ x.vs)) Al
  le : 4 * (lows ++ x.vs).length ≤ top.toNat
  rd : RdOK (top - BitVec.ofNat 64 (4 * (lows ++ x.vs).length)) (4 * (lows ++ x.vs).length)
  key : x.vs.length ≠ 0 → KOK (lows ++ x.vs).length x.vs.length

omit [XHost] in
/-- The walk over the whole array is the walk over the call's values. -/
theorem revGo_whole {V : Tables2} (lows : List (BitVec 32)) (x : Args V) (h : Handle) (d : Nat) (s : WS) :
    instRevGoF2 memoNever (arrOf (lows ++ x.vs)) (lows ++ x.vs).length x.vs.length h d s = instRevGoF2 memoNever x.args x.vs.length x.vs.length h d s := by
  have hs := SameTail.append (arrOf lows) x.args (n := x.vs.length) (by rw [x.size_args]; exact Nat.le_refl _) x.size_args.symm
  rw [size_arrOf] at hs
  rw [arrOf_append, List.length_append]
  exact revGo_tail hs _ (Nat.le_refl _) h d s

end ConLecheX86.F2.Prove.Walk.Range
