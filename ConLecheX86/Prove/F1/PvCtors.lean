import ConLecheX86.Prove.F1.PvTele

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F1.PvCtors

open ConLecheX86.Prove.F1

/-- The ghost values of a call: LREC (address, words), the state block `S`, ORD (base, words), INDBUF (base, words)
with the TYPE blocks at word offset `o` (`n`) and the CTOR blocks at word offset `oc` (`c`), the arena (base `B`,
words `AW`) and its store, and the declared parameter count `nPd`. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  S : BitVec 64
  ob : BitVec 64
  OW : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  n : Nat
  oc : Nat
  c : Nat
  B : BitVec 64
  AW : List (BitVec 64)
  st : Store
  nPd : Nat

/-- The number of constructors type `i` lists (word 4 of a TYPE block). -/
def cnt (x : Args) (i : Nat) : Nat := wn x.IW (x.o + 20 * i + 4)

/-- The ORD index of type `i`'s first listed constructor. -/
def pre (x : Args) (i : Nat) : Nat := ((List.range i).map (cnt x)).sum

def lastName (x : Args) (w : BitVec 64) : Option Nat :=
  (List.range x.c).foldl (fun acc y => if x.IW.getD (x.oc + 10 * y + 6) 0#64 = w then some y else acc) none

/-- Entry `pre i + j` (type `i`'s `j`-th listed name) passes validateIndH's checks of one listed constructor. -/
def CtorOK (x : Args) (i j : Nat) : Prop :=
  ∃ y, lastName x (x.OW.getD (2 * (pre x i + j)) 0#64) = some y ∧
    ((wn x.IW (x.oc + 10 * y)).testBit 0 = true → wn x.IW (x.oc + 10 * y + 1) = j) ∧
    ((wn x.IW (x.oc + 10 * y)).testBit 1 = true →
      x.IW.getD (x.oc + 10 * y + 2) 0#64 = x.IW.getD (x.o + 20 * i + 10) 0#64) ∧
    ∃ len, piTeleLenH x.st (wn x.IW (x.oc + 10 * y + 9)) 0 = .ok len ∧ x.nPd + wn x.IW (x.oc + 10 * y + 7) = len

/-! ### The find loop's fold -/

/-! ### ORD after the `k`-th store -/

/-! ### The prefix sums of the counts -/

/-! ### The measure: the types left, then the constructors left, then the place in the constructor's step -/

variable [XHost]

/-! ### The cut table -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact any_frame hm

/-- A give-up's memory: every part but the frame `R` dropped into `anyHeap`. -/
macro "xanyR" h:ident : tactic =>
  `(tactic| (have h1 := any_frame $h; (repeat (replace h1 := any_absorb h1)); exact h1))

end ConLecheX86.Prove.F1.PvCtors
