import X86WP.Heap.Store
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (words32_zero words64_zero)

namespace ConLecheX86.Compose.Bridge.FrPreSplit3H

def bOffs : List Nat :=
  [S_ARENA_TOP, S_ARENA_LIMIT, S_TAPP_BASE, S_TAPP_MASK, S_TAPP_SHIFT, S_TAPP_COUNT, S_TAPP_LIMIT,
   S_TLAM_BASE, S_TLAM_MASK, S_TLAM_SHIFT, S_TLAM_COUNT, S_TLAM_LIMIT,
   S_TPI_BASE, S_TPI_MASK, S_TPI_SHIFT, S_TPI_COUNT, S_TPI_LIMIT, 728, 736,
   S_BIH, W_ARENA, W_TAPP, W_TLAM, W_TPI]

def oOffs : List Nat := [S_ORDER_BASE, S_ORDER_N, W_ORDER]

/-- The two together. -/
def T9 : List Nat := bOffs ++ oOffs

/-- The heap layer's u32 cells are the store family's (`BiCells`' H area and the hot slots are the latter's;
the same lemma as `InstListW.heap_words32_eq`). -/
theorem pw32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.Store.pointsToWords32_nil]
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, ih]

/-- `words32_zero` for the store family's u32 cells, whichever family `LayoutCells` states it for. -/
theorem sw32_zero (a : BitVec 64) (n : Nat) :
    ConLecheX86.Prove.Store.pointsToWords32 a (List.replicate n (0 : BitVec 32)) =
      (a ↦ₛ List.replicate (4 * n) (0 : BitVec 8)) := by
  have h := words32_zero a n
  first
    | exact h
    | (rw [← pw32_eq]; exact h)

theorem pow_hot : (2 : Nat) ^ EL_LG_HOT = 4 := by decide

theorem w64z (a : BitVec 64) : (a ↦ₛ List.replicate 8 (0 : BitVec 8)) = (a ↦₆₄ (0 : BitVec 64)) := by
  have h := words64_zero a 1
  simp only [List.replicate, pointsToWords64, sepConj_emp] at h
  simpa using h.symm

/-- The zero words the two take, in the order of `zeroOffs`. -/
def taken3Z : List Nat := [S_TAPP_COUNT, S_TLAM_COUNT, S_TPI_COUNT, 728, 736, S_ORDER_N]

/-- The table view's offsets: T_GEN's five words, BVAR's base word, the bvar and T_GEN areas. -/
def T12 : List Nat :=
  [S_TGEN_BASE, S_TGEN_MASK, S_TGEN_SHIFT, S_TGEN_COUNT, S_TGEN_LIMIT, S_BVAR_BASE, W_BVAR, W_TGEN]

theorem pow_gen : (2 : Nat) ^ EL_LG_GEN = 8 := by decide

/-- The zero word the table view takes. -/
def taken4Z : List Nat := [S_TGEN_COUNT]

end ConLecheX86.Compose.Bridge.FrPreSplit3H

/-! ## The axioms of what this file adds -/
