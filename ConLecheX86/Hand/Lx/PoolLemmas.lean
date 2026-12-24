import ConLecheX86.Hand.Lx.Pool

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx

/-! ## The zero window -/

/-- A word of a zero word list is zero. -/
theorem getD_replicate_zero (n j : Nat) : (List.replicate n (0#64)).getD j 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- A u32 cell of a zero word list is zero. -/
theorem u32Of_replicate_zero (n c : Nat) : u32Of (List.replicate n (0#64)) c = 0 := by
  unfold u32Of
  rw [getD_replicate_zero]
  simp

/-- The zero pool is well formed: no record, every index cell 0. -/
theorem poolOK_zero (pb : BitVec 64) : PoolOK pb (List.replicate poolWordsN 0#64) := by
  refine ⟨List.length_replicate, Or.inl ?_, fun i _ => Or.inl ?_⟩
  · unfold bumpOf
    rw [getD_replicate_zero]
    rfl
  · unfold idxCell
    exact u32Of_replicate_zero _ _

/-! ## Growth -/

theorem poolExt_refl (pws : List (BitVec 64)) : PoolExt pws pws :=
  ⟨rfl, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem poolExt_trans {p1 p2 p3 : List (BitVec 64)} (h1 : PoolExt p1 p2) (h2 : PoolExt p2 p3) :
    PoolExt p1 p3 := by
  obtain ⟨l1, b1, k1⟩ := h1
  obtain ⟨l2, b2, k2⟩ := h2
  refine ⟨l2.trans l1, Nat.le_trans b1 b2, fun c h0 hc => ?_⟩
  rw [k2 c h0 (Nat.lt_of_lt_of_le hc b1), k1 c h0 hc]

/-! ## LX's words: the table's and the pool's -/

theorem tblWs_length {ws : List (BitVec 64)} (h : ws.length = 4194304) : (tblWs ws).length = lxTblWordsN := by
  unfold tblWs
  rw [List.length_take, h]
  rfl

theorem tblWs_append_poolWs (ws : List (BitVec 64)) : tblWs ws ++ poolWs ws = ws :=
  List.take_append_drop _ _

/-- LX's words are the table's cells and the pool's cells. -/
theorem lxCells_split (lxb : BitVec 64) {ws : List (BitVec 64)} (h : ws.length = 4194304) :
    (lxb ↦₆₄* ws) = TblCells lxb (tblWs ws) ∗ PoolCells lxb (poolWs ws) := by
  conv => lhs; rw [← tblWs_append_poolWs ws]
  rw [WordList.words_append, tblWs_length h]
  rfl

/-! ## A record under the old bump in a grown pool -/

/-- A record under the old bump keeps its count, its names and its invariant in a grown pool. -/
theorem namesAt_poolExt {pb : BitVec 64} {pws pws' : List (BitVec 64)} {off : Nat}
    (he : PoolExt pws pws') (hr : RecOK pb pws (bumpOf pws) off) :
    recN pws' off = recN pws off ∧ recNames pws' off = recNames pws off ∧
      RecOK pb pws' (bumpOf pws') off := by
  obtain ⟨_, hb, hk⟩ := he
  obtain ⟨h0, h4, hlt, hnz⟩ := hr
  have hn : recN pws' off = recN pws off := by
    unfold recN
    exact hk _ (by omega) (by omega)
  refine ⟨hn, ?_, ⟨h0, h4, ?_, hnz⟩⟩
  · unfold recNames
    rw [hn]
    unfold namesAt
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    exact hk _ (by omega) (by omega)
  · rw [hn]
    omega

/-! ## The index offset of a hash -/

/-! ## Low halves of pool addresses -/

end ConLecheX86.Hand.Lx
