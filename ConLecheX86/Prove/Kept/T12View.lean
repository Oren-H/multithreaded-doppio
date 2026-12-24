import ConLecheX86.Prove.Kept.PutView
import X86WP.Heap.Field

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Kept

theorem getD_set_self' {l : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem lo32_putT1_same {ws : List (BitVec 64)} {h : Nat} (v : Nat) (hl : h + 2 < ws.length) :
    lo32 ((putT1 ws h v).getD (h + 2) 0#64) = v % 2 ^ 32 := by
  simp only [putT1, lo32]
  rw [getD_set_self' _ hl, show (0 : Nat) = 8 * 0 + 0 from rfl,
    fld_putW_in _ _ (by decide) (by decide)]
  simp [fld, BitVec.toNat_ofNat]

theorem hi32_putT1 {ws : List (BitVec 64)} {h : Nat} (v : Nat) (hl : h + 2 < ws.length) :
    hi32 ((putT1 ws h v).getD (h + 2) 0#64) = hi32 (ws.getD (h + 2) 0#64) := by
  simp only [putT1, hi32]
  rw [getD_set_self' _ hl, fld_putW_above _ _ (by decide) (by decide)]

theorem hi32_putT2_same {ws : List (BitVec 64)} {h : Nat} (v : Nat) (hl : h + 2 < ws.length) :
    hi32 ((putT2 ws h v).getD (h + 2) 0#64) = v % 2 ^ 32 := by
  simp only [putT2, hi32]
  rw [getD_set_self' _ hl, fld_putW_in' _ _ (by decide) (by decide) (by decide)]
  simp [fld, BitVec.toNat_ofNat]

theorem lo32_putT2 {ws : List (BitVec 64)} {h : Nat} (v : Nat) (hl : h + 2 < ws.length) :
    lo32 ((putT2 ws h v).getD (h + 2) 0#64) = lo32 (ws.getD (h + 2) 0#64) := by
  simp only [putT2, lo32]
  rw [getD_set_self' _ hl, fld_putW_below _ _ (by decide) (by decide)]

theorem putT1_other {ws : List (BitVec 64)} {h j : Nat} (v : Nat) (hj : j ≠ h + 2) :
    (putT1 ws h v).getD j 0#64 = ws.getD j 0#64 := by
  simp only [putT1]; exact getD_set_ne _ _ _ (Ne.symm hj)

theorem putT2_other {ws : List (BitVec 64)} {h j : Nat} (v : Nat) (hj : j ≠ h + 2) :
    (putT2 ws h v).getD j 0#64 = ws.getD j 0#64 := by
  simp only [putT2]; exact getD_set_ne _ _ _ (Ne.symm hj)

end ConLecheX86.Prove.Kept
