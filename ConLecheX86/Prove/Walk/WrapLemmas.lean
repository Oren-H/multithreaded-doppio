import ConLecheX86.Prove.Walk.Memo

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Walk

/-- The words after `i` iterations of walk_wrap's loop: the stamps of slots `0 .. i-1` cleared. -/
def clearPrefix (i : Nat) (ws : List (BitVec 64)) : List (BitVec 64) :=
  ws.mapIdx (fun n w => if n % 2 = 1 ∧ n < 2 * i then putW w 0 .W32 0#32 else w)

theorem length_clearPrefix (i : Nat) (ws : List (BitVec 64)) : (clearPrefix i ws).length = ws.length := by
  simp [clearPrefix]

theorem clearPrefix_zero (ws : List (BitVec 64)) : clearPrefix 0 ws = ws := by
  apply List.ext_getElem (length_clearPrefix 0 ws)
  intro n h1 h2
  simp only [clearPrefix, List.getElem_mapIdx]
  rw [if_neg (by omega)]

/-- The word `2 i + 1` of `clearPrefix i ws` is still the original word. -/
theorem clearPrefix_getD_odd (i : Nat) (ws : List (BitVec 64)) (h : 2 * i + 1 < ws.length) :
    (clearPrefix i ws).getD (2 * i + 1) 0#64 = ws[2 * i + 1] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_clearPrefix]; exact h),
    Option.getD_some]
  simp only [clearPrefix, List.getElem_mapIdx]
  rw [if_neg (by omega)]

/-- **One iteration of the loop is one 4-byte store**: the low half of word `2 i + 1` := 0. -/
theorem clearPrefix_succ (i : Nat) (ws : List (BitVec 64)) (h : 2 * i + 1 < ws.length) :
    clearPrefix (i + 1) ws =
      (clearPrefix i ws).set (2 * i + 1) (putW ((clearPrefix i ws).getD (2 * i + 1) 0#64) 0 .W32 0#32) := by
  apply List.ext_getElem (by simp only [List.length_set, length_clearPrefix])
  intro n h1 h2
  simp only [List.getElem_set, clearPrefix_getD_odd i ws h]
  by_cases e : 2 * i + 1 = n
  · subst e
    simp only [if_true, clearPrefix, List.getElem_mapIdx]
    rw [if_pos (by omega)]
  · simp only [e, if_false, clearPrefix, List.getElem_mapIdx]
    by_cases o : n % 2 = 1 ∧ n < 2 * i
    · rw [if_pos (by omega), if_pos o]
    · rw [if_neg (by omega), if_neg o]

/-- **The loop's end**: once `2 i` covers the list, every stamp is cleared. -/
theorem clearPrefix_full (i : Nat) (ws : List (BitVec 64)) (h : ws.length ≤ 2 * i) :
    clearPrefix i ws = clearStamps ws := by
  apply List.ext_getElem (by rw [length_clearPrefix, length_clearStamps])
  intro n h1 h2
  rw [length_clearPrefix] at h1
  simp only [clearPrefix, clearStamps, List.getElem_mapIdx]
  by_cases o : n % 2 = 1
  · rw [if_pos ⟨o, by omega⟩, if_pos o]
  · rw [if_neg (by omega), if_neg o]

end ConLecheX86.Prove.Walk
