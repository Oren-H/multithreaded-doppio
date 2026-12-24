module

public import Doppio.Headline.File
public import Doppio.Bytes.Sha256Fast

/-!
# The SHA-256 of a file, by the fast check

`File.sha256` (`Doppio/Headline/File.lean`) finds the number `q` of a file in its rows; the fast check
(`Doppio/Bytes/Sha256Fast.lean`) takes the numbers as one list. They are the same numbers when every row but the last has
64 of them (`rowsOk`, a test on the data). Nothing here is trusted.
-/

public section

namespace Doppio.Bytes

/-- Every row has 64 numbers, the last one at most 64. -/
@[expose] def rowsOk : List (List Nat) → Bool
  | [] => true
  | [row] => Nat.ble row.length 64
  | row :: rows => Nat.beq row.length 64 && rowsOk rows

theorem getD_flatten : ∀ {rows : List (List Nat)}, rowsOk rows = true → ∀ q : Nat,
    rows.flatten.getD q 0 = (rows.getD (q / 64) []).getD (q % 64) 0
  | [], _, q => by simp
  | [row], h, q => by
    have hl : row.length ≤ 64 := Nat.le_of_ble_eq_true h
    by_cases hq : q < 64
    · rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
      simp
    · have h1 : 1 ≤ q / 64 := by omega
      obtain ⟨k, hk⟩ : ∃ k, q / 64 = k + 1 := ⟨q / 64 - 1, by omega⟩
      rw [hk]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]
      simp
  | row :: row' :: rows, h, q => by
    simp only [rowsOk, Bool.and_eq_true] at h
    have hl : row.length = 64 := Nat.eq_of_beq_eq_true h.1
    rw [List.flatten_cons]
    by_cases hq : q < 64
    · rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, q = 64 + k := ⟨q - 64, by omega⟩
      have e1 : (64 + k) / 64 = k / 64 + 1 := by omega
      have e2 : (64 + k) % 64 = k % 64 := by omega
      have ih := getD_flatten (rows := row' :: rows) h.2 k
      rw [e1, e2, List.getD_cons_succ, ← ih]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem chunk_eq {f : File} (hr : rowsOk f.rows = true) : f.chunk = fun q => f.rows.flatten.getD q 0 :=
  funext fun q => (getD_flatten hr q).symm

/-- **A run of whole chunks of a file, by one check**: the `n` chunks from the chunk `q` on lead from the hash value `s`
to the hash value `t`. `Sha256.hashChunks_append` puts two runs together. -/
theorem _root_.Doppio.File.hashChunks_of_check {f : File} {q n s t : Nat} {w : Sha256.Fast.Witness}
    (hr : rowsOk f.rows = true) (h : Sha256.Fast.check (f.rows.flatten.drop q) n s t w = true) :
    Sha256.hashChunks f.chunk n q s = t := by
  rw [chunk_eq hr]
  exact Sha256.Fast.hashChunks_of_check h

/-- **The SHA-256 of a file**, from the hash value `t` after its `n` whole chunks. -/
theorem _root_.Doppio.File.sha256_of_parts {f : File} {n t digest : Nat}
    (hc : Sha256.hashChunks f.chunk n 0 Sha256.iv = t)
    (h : (Nat.beq (Nat.div f.size 1024) n && Nat.beq (Sha256.finish f.chunk f.size t) digest) = true) :
    f.sha256 = digest := by
  rw [Bool.and_eq_true] at h
  rw [File.sha256, Sha256.sha256_of_chunks (Nat.eq_of_beq_eq_true h.1) hc]
  exact Nat.eq_of_beq_eq_true h.2

end Doppio.Bytes
