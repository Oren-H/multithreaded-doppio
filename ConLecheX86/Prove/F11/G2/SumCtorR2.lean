import ConLecheX86.Prove.F11.G2.SumCtorCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section R2

variable [XHost] (T : TierI)

omit [XHost] in
/-- The sixteenth factor of a right-nested chain replaced (the chunks `ROCells` of a loop head's memory). -/
theorem r_pins_at16 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 X Y Z : SepProp} (h : X ⊢ Y) :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ X ∗ Z ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ Y ∗ Z := by
  iterate 15 apply sepConj_mono_right
  exact sepConj_mono_left h

omit [XHost] in
/-- Two 32-bit cells of the lists of handles below `2^32` that agree: the handles agree. -/
theorem r_pins_eq32 {xs ys : List Handle} {j : Nat} (hx : j < xs.length) (hy : j < ys.length)
    (hbx : ∀ h ∈ xs, h < 2 ^ 32) (hby : ∀ h ∈ ys, h < 2 ^ 32)
    (he : (u32s xs).getD j 0#32 = (u32s ys).getD j 0#32) : xs[j]? = ys[j]? := by
  simp only [u32s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, Option.map_some, Option.getD_some] at he
  rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
  congr 1
  have h := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at h
  rwa [Nat.mod_eq_of_lt (hbx _ (List.getElem_mem hx)), Nat.mod_eq_of_lt (hby _ (List.getElem_mem hy))] at h

omit [XHost] in
/-- The pins done: the first `nP` arguments are the opened parameters. -/
theorem r_pins_take {xs ys : List Handle} {n : Nat} (hy : ys.length = n)
    (h : ∀ i, i < n → xs[i]? = ys[i]?) : xs.take n = ys := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  by_cases hi : i < n
  · rw [ite_eq_left hi]; exact h i hi
  · rw [ite_eq_right hi, List.getElem?_eq_none (by omega)]

omit [XHost] in
/-- Everything but the caller's frame `R` (after the 25 parts of a loop head's memory) given up as any heap. -/
theorem r_pins_drop {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25
    R : SepProp} {m : DataMem}
    (hm : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ A16 ∗ A17 ∗ A18 ∗
      A19 ∗ A20 ∗ A21 ∗ A22 ∗ A23 ∗ A24 ∗ A25 ∗ R) : m ⊨ anyHeap ∗ R := by
  iterate 24 apply any_absorb
  exact any_frame hm

end R2

end ConLecheX86.Prove.F11.G2.SumCtor
