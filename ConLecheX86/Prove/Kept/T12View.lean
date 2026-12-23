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

/-- **T1 after `kr_type_put`'s write** (plain tower). -/
theorem typeRead_putT1 {ws : List (BitVec 64)} {h : Nat} (v h' : Nat) (hl : h + 2 < ws.length) :
    typeRead (putT1 ws h v) false h' = if h' = h then v % 2 ^ 32 else typeRead ws false h' := by
  simp only [typeRead, Bool.false_eq_true, ↓reduceIte]
  split
  · subst h'; exact lo32_putT1_same v hl
  · rw [putT1_other v (by omega)]

/-- **T2 after `kr_wcore_put`'s plain write**. -/
theorem wcoreRead_putT2 {ws : List (BitVec 64)} {h : Nat} (v h' : Nat) (hl : h + 2 < ws.length) :
    wcoreRead (putT2 ws h v) h' = if h' = h then v % 2 ^ 32 else wcoreRead ws h' := by
  simp only [wcoreRead]
  split
  · subst h'; exact hi32_putT2_same v hl
  · rw [putT2_other v (by omega)]

/-- T2 is not touched by T1's write. -/
theorem wcoreRead_putT1 {ws : List (BitVec 64)} {h : Nat} (v h' : Nat) (hl : h + 2 < ws.length) :
    wcoreRead (putT1 ws h v) h' = wcoreRead ws h' := by
  simp only [wcoreRead]
  by_cases e : h' = h
  · subst h'; exact hi32_putT1 v hl
  · rw [putT1_other v (by omega)]

/-- T1 is not touched by T2's write. -/
theorem typeRead_putT2 {ws : List (BitVec 64)} {h : Nat} (e : Bool) (v h' : Nat) (hl : h + 2 < ws.length) :
    typeRead (putT2 ws h v) e h' = typeRead ws e h' := by
  simp only [typeRead]
  split
  · rfl
  · by_cases e' : h' = h
    · subst h'; exact lo32_putT2 v hl
    · rw [putT2_other v (by omega)]

end ConLecheX86.Prove.Kept
