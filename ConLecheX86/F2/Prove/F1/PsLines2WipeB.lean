import ConLecheX86.F2.Prove.F1.PsLines2Mem
import ConLecheX86.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F10.PartTwinC
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- Words one behind the other. -/
theorem words_append (a : BitVec 64) : ∀ (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = ((a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys)) := by
  intro xs
  induction xs generalizing a with
  | nil => intro ys; simp only [List.nil_append, pointsToWords64_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, emp_sepConj]
  | cons w xs ih =>
    intro ys
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, ih, sepConj_assoc, List.length_cons,
      show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega, BitVec.ofNat_add, ← BitVec.add_assoc]

/-- A block of eight words at `c`, the words before it and behind it. -/
theorem words_block (b c : BitVec 64) (j : Nat) (hc : c = b + BitVec.ofNat 64 (64 * j)) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (r' : List (BitVec 64)) :
    (b ↦₆₄* (List.replicate (8 * j) 0#64 ++ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r')) =
      ((b ↦₆₄* List.replicate (8 * j) 0#64) ∗ (c ↦₆₄ a0) ∗ ((c + 8#64) ↦₆₄ a1) ∗ ((c + 16#64) ↦₆₄ a2) ∗ ((c + 24#64) ↦₆₄ a3) ∗
        ((c + 32#64) ↦₆₄ a4) ∗ ((c + 40#64) ↦₆₄ a5) ∗ ((c + 48#64) ↦₆₄ a6) ∗ ((c + 56#64) ↦₆₄ a7) ∗ ((c + 64#64) ↦₆₄* r')) := by
  subst hc
  rw [words_append, List.length_replicate, show 8 * (8 * j) = 64 * j by omega]
  generalize b + BitVec.ofNat 64 (64 * j) = c
  simp only [pointsToWords64_cons, BitVec.add_assoc]
  rfl

theorem rep_block (j : Nat) (r' : List (BitVec 64)) : List.replicate (8 * j) 0#64 ++ 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 ::
    0#64 :: 0#64 :: r' = List.replicate (8 * (j + 1)) 0#64 ++ r' := by
  rw [show 8 * (j + 1) = 8 * j + 8 by omega, ← List.replicate_append_replicate, List.append_assoc]; rfl

/-- The last block: the table is empty. -/
theorem zeros_last (j n tot : Nat) (h : j + 1 = n) (ht : 8 * n = tot) : List.replicate (8 * j) 0#64 ++ 0#64 :: 0#64 :: 0#64 :: 0#64 ::
    0#64 :: 0#64 :: 0#64 :: 0#64 :: [] = List.replicate tot 0#64 := by
  subst ht; subst h; rw [rep_block, List.append_nil]

theorem eight {r : List (BitVec 64)} (h : 8 ≤ r.length) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 r', r = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r' := by
  match r, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r', _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

theorem clean_cons (n : Nat) : ∃ a, List.replicate (n + 1) 0#64 = a :: List.replicate n 0#64 := ⟨_, List.replicate_succ⟩

/-- `RdCells` without the keys of one table. -/
def RdN (S : BitVec 64) (g : Rd) : SepProp :=
  (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗ ((S + 2424848#64) ↦₃₂ g.noff) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗ memRegion (S + 2424860#64) 28 ∗
    ((S + 2424888#64) ↦₆₄ g.lim) ∗ memRegion (S + 2424896#64) 128

theorem rdCells_keys (S : BitVec 64) (g : Rd) : RdCells S g = (((S + 2097152#64) ↦₆₄* g.kn) ∗ ((S + 2162688#64) ↦₆₄* g.km) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ RdN S g) := by
  unfold RdCells RdN
  ac_rfl

end ConLecheX86.F2.Prove.F1.PsLines2
