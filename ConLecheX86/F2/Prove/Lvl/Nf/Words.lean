import ConLecheX86.Level.Nf

namespace ConLecheX86.F2.Prove.Lvl.Nf
open ConLecheX86.Level.Nf

/-- Piece number `i` of an array of words. -/
def pcAt (W : List (BitVec 64)) (i : Nat) : Piece :=
  ⟨W.getD (5 * i) 0#64, W.getD (5 * i + 1) 0#64, W.getD (5 * i + 2) 0#64, W.getD (5 * i + 3) 0#64, ((W.getD (5 * i + 4) 0#64).setWidth 32).toNat, (W.getD (5 * i + 4) 0#64 >>> 32).toNat⟩

/-- `n` pieces from piece `f` on. -/
def pcs (W : List (BitVec 64)) (f n : Nat) : List Piece := (List.range' f n).map (pcAt W)

theorem pcs_length (W : List (BitVec 64)) (f n : Nat) : (pcs W f n).length = n := by simp [pcs]

theorem pcs_zero (W : List (BitVec 64)) (f : Nat) : pcs W f 0 = [] := rfl

theorem pcs_succ (W : List (BitVec 64)) (f n : Nat) : pcs W f (n + 1) = pcAt W f :: pcs W (f + 1) n := by simp [pcs, List.range'_succ]

theorem pcs_last (W : List (BitVec 64)) (f n : Nat) : pcs W f (n + 1) = pcs W f n ++ [pcAt W (f + n)] := by simp [pcs, List.range'_concat]

theorem pcs_append (W : List (BitVec 64)) (f n m : Nat) : pcs W f (n + m) = pcs W f n ++ pcs W (f + n) m := by
  simp only [pcs, ← List.map_append, List.range'_append_1]

theorem pcs_getElem? (W : List (BitVec 64)) {f n i : Nat} (h : i < n) : (pcs W f n)[i]? = some (pcAt W (f + i)) := by
  simp [pcs, h]

/-- The same words, the same piece. -/
theorem pcAt_congr {W W' : List (BitVec 64)} {i : Nat} (h : ∀ j, 5 * i ≤ j → j < 5 * i + 5 → W'.getD j 0#64 = W.getD j 0#64) : pcAt W' i = pcAt W i := by
  unfold pcAt
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]

theorem pcs_congr {W W' : List (BitVec 64)} {f n : Nat} (h : ∀ j, 5 * f ≤ j → j < 5 * (f + n) → W'.getD j 0#64 = W.getD j 0#64) : pcs W' f n = pcs W f n := by
  unfold pcs
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range'_1.mp hi
  exact pcAt_congr fun j h1 h2 => h j (by omega) (by omega)

/-- A stretch of a stretch. -/
theorem pcs_slice (W : List (BitVec 64)) {n f e : Nat} (hf : f ≤ e) (he : e ≤ n) : ((pcs W 0 n).drop f).take (e - f) = pcs W f (e - f) := by
  have h1 : pcs W 0 n = pcs W 0 f ++ (pcs W f (e - f) ++ pcs W e (n - e)) := by
    have e1 := pcs_append W f (e - f) (n - e)
    rw [show f + (e - f) = e by omega] at e1
    rw [← e1]
    have e2 := pcs_append W 0 f (e - f + (n - e))
    rw [Nat.zero_add] at e2
    rw [← e2]; congr 1; omega
  rw [h1, List.drop_left' (pcs_length ..), List.take_left' (pcs_length ..)]

end ConLecheX86.F2.Prove.Lvl.Nf
