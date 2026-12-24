import ConLecheX86.Prove.Kept.PutView

open Kraken.X64

namespace ConLecheX86.Prove.Kept

/-- Changing a predicate at one point `j < n` from false to true adds one to its count over `range n`. -/
theorem countP_range_bump (p q : Nat → Bool) {j : Nat} :
    ∀ n, j < n → p j = false → q j = true → (∀ i, i ≠ j → q i = p i) →
      (List.range n).countP q = (List.range n).countP p + 1
  | 0, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, hj, hp, hq, heq => by
    rw [List.range_succ, List.countP_append, List.countP_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [countP_range_bump p q n hj' hp hq heq]
      have : q n = p n := heq n (by omega)
      simp [this]; omega
    · have hc : (List.range j).countP q = (List.range j).countP p := by
        apply List.countP_congr
        intro i hi
        rw [heq i (by simp at hi; omega)]
      rw [hc]; simp [hp, hq]

namespace XImg

theorem slot_set (t : XImg) (j : Nat) (w : BitVec 64) (i : Nat) (hj : j < t.slots.length) :
    ({ t with slots := t.slots.set j w } : XImg).slot i = if i = j then w else t.slot i := by
  simp only [slot]
  by_cases h : i = j
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem stopAux_lt (t : XImg) (h : Nat) : ∀ f d, t.stopAux h f d < t.n
  | 0, d => t.place_lt h d
  | f + 1, d => by
    simp only [stopAux]
    split
    · exact t.place_lt h d
    · split
      · exact t.place_lt h d
      · exact stopAux_lt t h f (d + 1)

theorem stop_lt (t : XImg) (h : Nat) : t.stop h < t.n :=
  stopAux_lt t h _ _

theorem hi32_new (h top : Nat) (hh : h < 2 ^ 32) (ht : top < 2 ^ 32) :
    hi32 (BitVec.ofNat 64 (h + 2 ^ 32 * top)) = top := by
  simp only [hi32, X86WP.Heap.fld, BitVec.toNat_ofNat]
  have : h + 2 ^ 32 * top < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hh, Nat.zero_add, Nat.mod_eq_of_lt ht]

theorem lo32_new (h top : Nat) (hh : h < 2 ^ 32) (ht : top < 2 ^ 32) :
    lo32 (BitVec.ofNat 64 (h + 2 ^ 32 * top)) = h := by
  simp only [lo32, X86WP.Heap.fld, BitVec.toNat_ofNat]
  have : h + 2 ^ 32 * top < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

theorem new_ne (h top : Nat) (hh : h < 2 ^ 32) (ht : 1 ≤ top) (ht' : top < 2 ^ 30) :
    BitVec.ofNat 64 (h + 2 ^ 32 * top) ≠ 0#64 := by
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem setRec_length (recs : List (BitVec 64)) (x k v : Nat) : (setRec recs x k v).length = recs.length := by
  simp [setRec]

end XImg

/-- **`kr_x_put` keeps `XOK`.** -/
theorem XOK.putK {t : XImg} (hok : XOK t) (k h v : Nat) (hh : h < 2 ^ 32) (h0 : h ≠ 0) : XOK (t.putK k h v) := by
  unfold XImg.putK
  split
  ·
    exact { hok with
      rlen := by simp [XImg.setRec_length, hok.rlen]
      rwrap := by simp only [XImg.setRec_length]; exact hok.rwrap }
  · split
    · rename_i hz hroom
      have hz' : t.slot (t.stop h) = 0#64 := by simpa using hz
      obtain ⟨hc, ht⟩ := hroom
      have hjn : t.stop h < t.n := XImg.stop_lt t h
      have hjl : t.stop h < t.slots.length := by rw [hok.len]; exact hjn
      have hrc := hok.rlim_le
      simp only [cXrec] at hrc
      have hne := XImg.new_ne h t.top hh hok.top_pos (by omega)
      have hs : ∀ i, (t.slots.set (t.stop h) (BitVec.ofNat 64 (h + 2 ^ 32 * t.top))).getD i 0#64 =
          if i = t.stop h then BitVec.ofNat 64 (h + 2 ^ 32 * t.top) else t.slots.getD i 0#64 := by
        intro i
        by_cases hi : i = t.stop h
        · subst hi; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hjl]
        · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
      refine
        { lg_pos := hok.lg_pos
          lg_le := hok.lg_le
          len := by simp [XImg.n] at hok ⊢; exact hok.len
          count := ?_
          limit := by simp; omega
          limit_lt := by simp [XImg.n] at hok ⊢; exact hok.limit_lt
          idx := ?_
          top_pos := by simp
          top_le := by simp; omega
          rlim_le := hok.rlim_le
          rlen := by simp [XImg.setRec_length, hok.rlen]
          mwrap := by simp only [List.length_set]; exact hok.mwrap
          rwrap := by simp only [XImg.setRec_length, List.length_set]; exact hok.rwrap
          ord := hok.ord
          key := ?_ }
      · have hc0 := hok.count
        simp only [XImg.occ, XImg.slot, XImg.n, ← List.countP_eq_length_filter] at hc0 ⊢
        rw [hc0]
        symm
        refine countP_range_bump _ _ (j := t.stop h) _ hjn ?_ ?_ ?_
        · simp only [XImg.slot] at hz'; simp only [hz', bne_self_eq_false]
        · simp only [hs, if_pos rfl]; simpa using hne
        · intro i hi
          simp only [hs, if_neg hi]
      · intro i hi hsi
        simp only [XImg.slot, XImg.n] at hi hsi ⊢
        rw [hs i] at hsi ⊢
        split
        · rename_i hij; subst hij
          rw [XImg.hi32_new h t.top hh (by have := hok.top_le_c; simp [cXrec] at this; omega)]; simp
        · rename_i hij
          rw [if_neg hij] at hsi
          have := hok.idx i (by simp [XImg.n]; omega) hsi
          exact Nat.lt_succ_of_lt this
      · intro i hi hsi
        simp only [XImg.slot, XImg.n] at hi hsi ⊢
        rw [hs i] at hsi ⊢
        split
        · rename_i hij; subst hij
          rw [XImg.lo32_new h t.top hh (by have := hok.top_le_c; simp [cXrec] at this; omega)]; exact h0
        · rename_i hij
          rw [if_neg hij] at hsi
          exact hok.key i (by simp [XImg.n]; omega) hsi
    · exact hok

/-- **`pm_put` keeps `PairOK`.** -/
theorem PairOK.put {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) : PairOK (p.put e a b r) :=
  { lg_le := hok.lg_le
    len := by simp [PairImg.put, PairImg.n] at hok ⊢; exact hok.len
    wrap := by simp only [PairImg.put, List.length_set]; exact hok.wrap }

end ConLecheX86.Prove.Kept
