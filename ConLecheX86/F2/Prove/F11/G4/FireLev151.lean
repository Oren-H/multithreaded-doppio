import ConLecheX86.F2.Prove.F11.G4.FireBase151
import X86WP.Rules.AddrArith
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

variable (T : TierI) [XHost]

/-! ## Helpers (local copies; the originals are named in each docstring) -/

section Helpers

omit [XHost] in
theorem and4_toNat (x : BitVec 64) : (x &&& 4#64).toNat = x.toNat / 2 ^ 2 % 2 ^ 1 * 2 ^ 2 := by
  rw [BitVec.toNat_and]
  rw [show (4#64 : BitVec 64).toNat = (2 ^ 1 - 1) <<< 2 from by decide,
    ConLecheX86.Prove.Store.and_mask]

omit [XHost] in
/-- **The arena with one unit split out**. Unit
`j` sits at `a = B + 4j` and holds `v`, the handle `lsnode2` reads there. The rest of the arena is framed off as an
opaque `F`, so that the same rewrite serves the step's assertion and the cut's. -/
theorem arena_u32 {B : BitVec 64} {us : List (BitVec 32)} {j : Nat} (hj : j < us.length)
    {a : BitVec 64} (ha : a = B + BitVec.ofNat 64 (4 * j))
    {v : Nat} (hv : (us.getD j 0#32).toNat = v) :
    ∃ F : SepProp, X86WP.Heap.pointsToWords32 B us = ((a ↦₃₂ BitVec.ofNat 32 v) ∗ F) := by
  have hval : us.getD j 0#32 = BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hv, Nat.mod_eq_of_lt (BitVec.isLt _)]
  exact ⟨_, by rw [X86WP.Heap.WordList.words32_cell B us j hj, ha, hval]⟩

omit [XHost] in
/-- One more level handle joins the cells written at the loop's cut. -/
theorem csLev_succ (y : IArgs T FireArgs) (j : Nat) (hj : j < nL T y) :
    csLev T y (j + 1) = csLev T y j ++ [BitVec.ofNat 32 (lvs T y)[j]] := by
  simp only [csLev, List.append_assoc, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, List.map_append, List.map_cons, List.map_nil]

omit [XHost] in
theorem csPad_even (y : IArgs T FireArgs) (h : nL T y % 2 = 0) : csPad T y = csLev T y (nL T y) := by
  have h' : (lvs T y).length % 2 = 0 := h
  simp only [csPad, csLev, levCells, List.take_of_length_le (Nat.le_refl _), h']
  simp

omit [XHost] in
theorem csPad_odd (y : IArgs T FireArgs) (h : nL T y % 2 = 1) :
    csPad T y = csLev T y (nL T y) ++ [0#32] := by
  have h' : (lvs T y).length % 2 = 1 := h
  simp only [csPad, csLev, levCells, List.take_of_length_le (Nat.le_refl _), List.append_assoc, h']
  simp

end Helpers

end ConLecheX86.F2.Prove.F11.G4.AuxFire151
