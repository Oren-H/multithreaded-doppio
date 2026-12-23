import X86WP.Heap.Pick
import X86WP.Heap.Store

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Cap16.ZeroSide

/-- A full 8-byte store of zero at byte 0 of a word leaves the word zero, whatever it held. -/
theorem putW_W64_zero (x : BitVec 64) : putW x 0 .W64 0#64 = 0#64 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  simp only [putW, Width.bytes]
  rw [Nat.div_eq_of_lt (by simpa using hx)]
  simp [Nat.mod_one]

/-- The region's words once the first `k` words are zero. -/
def zeroPrefix (k : Nat) (ws : List (BitVec 64)) : List (BitVec 64) :=
  ws.mapIdx (fun n w => if n < k then 0#64 else w)

theorem length_zeroPrefix (k : Nat) (ws : List (BitVec 64)) :
    (zeroPrefix k ws).length = ws.length := by
  simp [zeroPrefix]

theorem zeroPrefix_zero (ws : List (BitVec 64)) : zeroPrefix 0 ws = ws := by
  apply List.ext_getElem (length_zeroPrefix 0 ws)
  intro n h1 h2
  simp only [zeroPrefix, List.getElem_mapIdx]
  rw [if_neg (by omega)]

/-- **One store is one step**: the word `k` := 0. -/
theorem zeroPrefix_succ (k : Nat) (ws : List (BitVec 64)) :
    zeroPrefix (k + 1) ws = (zeroPrefix k ws).set k 0#64 := by
  apply List.ext_getElem (by simp only [List.length_set, length_zeroPrefix])
  intro n h1 h2
  simp only [List.getElem_set]
  by_cases e : k = n
  · subst e
    simp only [if_true, zeroPrefix, List.getElem_mapIdx]
    rw [if_pos (by omega)]
  · simp only [e, if_false, zeroPrefix, List.getElem_mapIdx]
    by_cases o : n < k
    · rw [if_pos (by omega), if_pos o]
    · rw [if_neg (by omega), if_neg o]

/-- **One turn of the loop is eight stores**: the words `k .. k + 7` := 0, in order. Proved by element
extensionality rather than by eight rewrites, so no chain of `k + 1 + 1 + ...` indices has to be normalised. -/
theorem zeroPrefix_eight (k : Nat) (ws : List (BitVec 64)) :
    ((((((((zeroPrefix k ws).set k 0#64).set (k + 1) 0#64).set (k + 2) 0#64).set (k + 3) 0#64).set
      (k + 4) 0#64).set (k + 5) 0#64).set (k + 6) 0#64).set (k + 7) 0#64
      = zeroPrefix (k + 8) ws := by
  rw [show k + 8 = k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega,
    zeroPrefix_succ, zeroPrefix_succ, zeroPrefix_succ, zeroPrefix_succ, zeroPrefix_succ,
    zeroPrefix_succ, zeroPrefix_succ, zeroPrefix_succ]

/-- **The loop's end**: once `k` covers the list, every word is zero. -/
theorem zeroPrefix_full (k : Nat) (ws : List (BitVec 64)) (h : ws.length ≤ k) :
    zeroPrefix k ws = List.replicate ws.length 0#64 := by
  apply List.ext_getElem (by rw [length_zeroPrefix, List.length_replicate])
  intro n h1 h2
  rw [length_zeroPrefix] at h1
  simp only [zeroPrefix, List.getElem_mapIdx, List.getElem_replicate]
  rw [if_pos (by omega)]

end ConLecheX86.Prove.Cap16.ZeroSide
