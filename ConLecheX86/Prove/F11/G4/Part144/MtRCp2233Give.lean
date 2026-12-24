import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-! ## The thirteen frame slots -/

/-- **Thirteen word cells written out**, so that a view whose factors name `sp + 8 k` directly can be shown to
entail them (`cellsDown` itself nests the additions one `8#64` at a time). -/
theorem cellsDown13 (r : BitVec 64) :
    cellsDown r 13 = memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗
      memRegion (r + 48#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 64#64) 8 ∗
      memRegion (r + 72#64) 8 ∗ memRegion (r + 80#64) 8 ∗ memRegion (r + 88#64) 8 ∗
      memRegion (r + 96#64) 8 := by
  have e1 : r + 8#64 + 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 16#64 + 8#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 + 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 32#64 + 8#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 + 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 48#64 + 8#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 56#64 + 8#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 64#64 + 8#64 = r + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r + 72#64 + 8#64 = r + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r + 80#64 + 8#64 = r + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : r + 88#64 + 8#64 = r + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [cellsDown, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, sepConj_emp]

/-! ## The room given back -/

/-! ## The allocation tail -/

/-- **A `movl`-written slot and its upper half are one cell** (the shape the stepper leaves behind: the
addresses are already normalised, so the upper half names `a + 4` as its own number). -/
theorem slot32_pair (a b : BitVec 64) (v : BitVec 32) (hb : b = a + 4#64) :
    (a ↦₃₂ v) ∗ memRegion b 4 ⊢ memRegion a 8 := by
  subst hb
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split a 4 4 (by decide)]
  exact sepConj_mono (pointsTo32_memRegion a v) (Entails.refl _)

theorem merge_head {A B C D D' : SepProp} (h : A ∗ B ⊢ C) (hd : D ⊢ D') : A ∗ B ∗ D ⊢ C ∗ D' := by
  rw [← sepConj_assoc]
  exact sepConj_mono h hd

/-- **A W_IB list of `n` handles is `4 n` bytes.** -/
theorem ibList_memRegion' (L : BitVec 64) (hs : List Handle) (n : Nat) (hn : hs.length = n)
    (h : 4 * n ≤ 2 ^ 64) : IbList L (u32s hs) ⊢ memRegion L (4 * n) := by
  have hl : (u32s hs).length = n := by rw [List.length_map]; exact hn
  rw [show 4 * n = 4 * (u32s hs).length from by rw [hl]]
  exact ibList_memRegion (u32s hs) L (by rw [hl]; lia)

end ConLecheX86.Prove.F11.G4.Part144.MinorTy
