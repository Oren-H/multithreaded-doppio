import ConLecheX86.Prove.F1.ObjView
import ConLecheX86.Prove.F1.IndApart

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

/-- The areas' tops (LISTBUF, INDBUF, RULEBUF) as word indices. -/
structure Tops where
  l : Nat
  i : Nat
  r : Nat

/-- The tops of the cells `c`. -/
def tops (c : Cells) : Tops := ⟨c.LA.n, c.IA.n, c.RA.n⟩

theorem tops_l (c : Cells) : (tops c).l = c.LA.n := rfl
theorem tops_r (c : Cells) : (tops c).r = c.RA.n := rfl

/-- Every word of the window `[a, a + n)` lies in `[t0, t1)`. -/
def WinIn (a n t0 t1 : Nat) : Prop := ∀ j, IndWin a n j → t0 ≤ j ∧ j < t1

/-- The windows `[a, a + n)` and `[a', a' + n')` share no word. -/
def WinApart (a n a' n' : Nat) : Prop := ∀ j, IndWin a n j → IndWin a' n' j → False

/-- The word offset that the pointer word `q` of `W` names in the area at `b`. -/
def wOff (W : List (BitVec 64)) (b : BitVec 64) (q : Nat) : Nat := (W.getD q 0#64 - b).toNat / 8

/-- The NAT-list fields of a block of kind `k`, by the block word of their pointer (the count is the next word):
TYPE `all` 1, `ctors` 3, `levelParams` 8; CTOR `levelParams` 4; REC `all` 1, `levelParams` 5. -/
def natFields (k : Nat) : List Nat :=
  if k = 1 then [1, 3, 8] else if k = 2 then [4] else if k = 3 then [1, 5] else []

/-- **The block of kind `k` (1..4) at `o` is fresh in `[t0, t1)`.** -/
def FreshBlk (k : Nat) (W : List (BitVec 64)) (lb rb : BitVec 64) (o : Nat) (t0 t1 : Tops) : Prop :=
  (∀ f ∈ natFields k, WinIn (wOff W lb (o + f)) (wn W (o + f + 1)) t0.l t1.l) ∧
  (∀ f ∈ natFields k, ∀ f' ∈ natFields k, f ≠ f' →
    WinApart (wOff W lb (o + f)) (wn W (o + f + 1)) (wOff W lb (o + f')) (wn W (o + f' + 1))) ∧
  (k = 3 → WinIn (wOff W rb (o + 12)) (4 * wn W (o + 13)) t0.r t1.r)

/-- **`n` blocks of kind `k` from `o0` are fresh in `[t0, t1)` and apart from each other.** -/
def ListFresh (k : Nat) (W : List (BitVec 64)) (lb rb : BitVec 64) (o0 n : Nat) (t0 t1 : Tops) : Prop :=
  (∀ i, i < n → FreshBlk k W lb rb (o0 + blockWords k * i) t0 t1) ∧
  (∀ i i', i < n → i' < n → i ≠ i' → ∀ f ∈ natFields k, ∀ f' ∈ natFields k,
    WinApart (wOff W lb (o0 + blockWords k * i + f)) (wn W (o0 + blockWords k * i + f + 1))
      (wOff W lb (o0 + blockWords k * i' + f')) (wn W (o0 + blockWords k * i' + f' + 1))) ∧
  (k = 3 → ∀ i i', i < n → i' < n → i ≠ i' →
    WinApart (wOff W rb (o0 + blockWords k * i + 12)) (4 * wn W (o0 + blockWords k * i + 13))
      (wOff W rb (o0 + blockWords k * i' + 12)) (4 * wn W (o0 + blockWords k * i' + 13)))

/-- **The block of kind `k` at `o` is fresh in `[t0, t1)`**: `FreshBlk` for kinds 1..4. For IND, `IndApart` over
its three lists (words 8/9 TYPEs, 3/4 CTORs, 6/7 RECs, pointers into INDBUF at `ib`). -/
def Fresh (k : Nat) (W : List (BitVec 64)) (ib lb rb : BitVec 64) (o : Nat) (t0 t1 : Tops) : Prop :=
  if k = 5 then
    IndApart W lb rb (wOff W ib (o + 8)) (wOff W ib (o + 3)) (wOff W ib (o + 6)) (wn W (o + 9)) (wn W (o + 4))
      (wn W (o + 7))
  else FreshBlk k W lb rb o t0 t1

theorem fresh_ind (W : List (BitVec 64)) (ib lb rb : BitVec 64) (o : Nat) (t0 t1 : Tops) :
    Fresh 5 W ib lb rb o t0 t1 =
      IndApart W lb rb (wOff W ib (o + 8)) (wOff W ib (o + 3)) (wOff W ib (o + 6)) (wn W (o + 9))
        (wn W (o + 4)) (wn W (o + 7)) := by
  simp only [Fresh, ↓reduceIte]

theorem fresh_blk {k : Nat} (hk : k ≠ 5) (W : List (BitVec 64)) (ib lb rb : BitVec 64) (o : Nat) (t0 t1 : Tops) :
    Fresh k W ib lb rb o t0 t1 = FreshBlk k W lb rb o t0 t1 := by
  simp only [Fresh, hk, ↓reduceIte]

/-- A RULE block has no NAT list and no rule array: it is always fresh. -/
theorem freshBlk_rule (W : List (BitVec 64)) (lb rb : BitVec 64) (o : Nat) (t0 t1 : Tops) :
    FreshBlk 4 W lb rb o t0 t1 :=
  ⟨fun _ h => by simp [natFields] at h, fun _ h => by simp [natFields] at h, fun h => by cases h⟩

/-- A list of RULEs is always fresh. -/
theorem listFresh_rule (W : List (BitVec 64)) (lb rb : BitVec 64) (o0 n : Nat) (t0 t1 : Tops) :
    ListFresh 4 W lb rb o0 n t0 t1 :=
  ⟨fun _ _ => freshBlk_rule W lb rb _ t0 t1, fun _ _ _ _ _ _ h => by simp [natFields] at h, fun h => by cases h⟩

/-! ## Windows -/

theorem WinIn.mono {a n t0 t1 u0 u1 : Nat} (h : WinIn a n t0 t1) (h0 : u0 ≤ t0) (h1 : t1 ≤ u1) :
    WinIn a n u0 u1 := fun j hj => by have := h j hj; omega

/-- Windows in two ranges that share no index are apart. -/
theorem WinApart.of_sep {a n a' n' t0 t1 u0 u1 : Nat} (h : WinIn a n t0 t1) (h' : WinIn a' n' u0 u1)
    (hs : t1 ≤ u0 ∨ u1 ≤ t0) : WinApart a n a' n' := fun j hj hj' => by
  have := h j hj; have := h' j hj'; omega

/-- The window `[o, o + n)` lies in `[t0, t1)` when `t0 ≤ o` and `o + n ≤ t1`. -/
theorem winIn_of {o n t0 t1 : Nat} (h0 : t0 ≤ o) (h1 : o + n ≤ t1) : WinIn o n t0 t1 := fun j hj => by
  unfold IndWin at hj; omega

/-- The pointer `b + 8 o` names the word `o`. -/
theorem wOff_eq {W : List (BitVec 64)} {b : BitVec 64} {q o : Nat}
    (hq : W.getD q 0#64 = b + BitVec.ofNat 64 (8 * o)) (ho : 8 * o < 2 ^ 64) : wOff W b q = o := by
  unfold wOff
  rw [hq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

/-- A `ListIn` pointer of an area that does not wrap names its offset. -/
theorem wOff_of_listIn {W : List (BitVec 64)} {q : Nat} {A : Area} {w o : Nat} {cnt : BitVec 64}
    (hA : A.OK) (hl : ListIn A.b A.n w (W.getD q 0#64) cnt o) : wOff W A.b q = o := by
  obtain ⟨hp, hb⟩ := hl
  obtain ⟨hn, hw⟩ := hA
  exact wOff_eq hp (by omega)

/-! ## Moving the tops and keeping the words -/

theorem FreshBlk.mono {k : Nat} {W : List (BitVec 64)} {lb rb : BitVec 64} {o : Nat} {t0 t1 u0 u1 : Tops}
    (h : FreshBlk k W lb rb o t0 t1) (hl0 : u0.l ≤ t0.l) (hl1 : t1.l ≤ u1.l) (hr0 : u0.r ≤ t0.r)
    (hr1 : t1.r ≤ u1.r) : FreshBlk k W lb rb o u0 u1 :=
  ⟨fun f hf => (h.1 f hf).mono hl0 hl1, h.2.1, fun hk => (h.2.2 hk).mono hr0 hr1⟩

theorem natFields_lt {k f : Nat} (hf : f ∈ natFields k) : f + 1 < blockWords k := by
  unfold natFields at hf
  by_cases h1 : k = 1
  · subst h1; simp at hf; rcases hf with rfl | rfl | rfl <;> decide
  by_cases h2 : k = 2
  · subst h2; simp at hf; subst hf; decide
  by_cases h3 : k = 3
  · subst h3; simp at hf; rcases hf with rfl | rfl <;> decide
  simp [h1, h2, h3] at hf

theorem rec_lt : 13 < blockWords 3 := by decide

/-- A block's freshness reads only its own words. -/
theorem FreshBlk.congr {k : Nat} {W W' : List (BitVec 64)} {lb rb : BitVec 64} {o : Nat} {t0 t1 : Tops}
    (hw : ∀ j, j < blockWords k → W'.getD (o + j) 0#64 = W.getD (o + j) 0#64)
    (h : FreshBlk k W lb rb o t0 t1) : FreshBlk k W' lb rb o t0 t1 := by
  have ho : ∀ f ∈ natFields k, wOff W' lb (o + f) = wOff W lb (o + f) := fun f hf => by
    unfold wOff; rw [hw f (by have := natFields_lt hf; omega)]
  have hn : ∀ f ∈ natFields k, wn W' (o + f + 1) = wn W (o + f + 1) := fun f hf => by
    unfold wn; rw [Nat.add_assoc, hw (f + 1) (natFields_lt hf)]
  refine ⟨fun f hf => ?_, fun f hf f' hf' hne => ?_, fun hk => ?_⟩
  · rw [ho f hf, hn f hf]; exact h.1 f hf
  · rw [ho f hf, hn f hf, ho f' hf', hn f' hf']; exact h.2.1 f hf f' hf' hne
  · subst hk
    have e1 : wOff W' rb (o + 12) = wOff W rb (o + 12) := by unfold wOff; rw [hw 12 (by decide)]
    have e2 : wn W' (o + 13) = wn W (o + 13) := by unfold wn; rw [hw 13 (by decide)]
    rw [e1, e2]; exact h.2.2 rfl

/-! ## A list of blocks, one block at a time -/

theorem ListFresh.nil (k : Nat) (W : List (BitVec 64)) (lb rb : BitVec 64) (o0 : Nat) (t0 t1 : Tops) :
    ListFresh k W lb rb o0 0 t0 t1 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- A block's NAT-list window lies in its block's range. -/
theorem ListFresh.win {k : Nat} {W : List (BitVec 64)} {lb rb : BitVec 64} {o0 n : Nat} {t0 t1 : Tops}
    (h : ListFresh k W lb rb o0 n t0 t1) {i f : Nat} (hi : i < n) (hf : f ∈ natFields k) :
    WinIn (wOff W lb (o0 + blockWords k * i + f)) (wn W (o0 + blockWords k * i + f + 1)) t0.l t1.l :=
  (h.1 i hi).1 f hf

/-- Two distinct NAT-list fields of a list of blocks are apart. -/
theorem ListFresh.apart {k : Nat} {W : List (BitVec 64)} {lb rb : BitVec 64} {o0 n : Nat} {t0 t1 : Tops}
    (h : ListFresh k W lb rb o0 n t0 t1) {i i' f f' : Nat} (hi : i < n) (hi' : i' < n) (hf : f ∈ natFields k)
    (hf' : f' ∈ natFields k) (hne : i ≠ i' ∨ f ≠ f') :
    WinApart (wOff W lb (o0 + blockWords k * i + f)) (wn W (o0 + blockWords k * i + f + 1))
      (wOff W lb (o0 + blockWords k * i' + f')) (wn W (o0 + blockWords k * i' + f' + 1)) := by
  by_cases hii : i = i'
  · subst hii
    have hff : f ≠ f' := by
      rcases hne with h' | h'
      · exact absurd rfl h'
      · exact h'
    exact (h.1 i hi).2.1 f hf f' hf' hff
  · exact h.2.1 i i' hi hi' hii f hf f' hf'

/-- The list grows by one block that is fresh in `[t1, t2)`, the earlier blocks fresh in `[t0, t1)`. Its words
are those of `W'`, which keeps the earlier blocks' words. -/
theorem ListFresh.snoc {k : Nat} {W W' : List (BitVec 64)} {lb rb : BitVec 64} {o0 n : Nat} {t0 t1 t2 : Tops}
    (h : ListFresh k W lb rb o0 n t0 t1)
    (hw : ∀ j, j < blockWords k * n → W'.getD (o0 + j) 0#64 = W.getD (o0 + j) 0#64)
    (hb : FreshBlk k W' lb rb (o0 + blockWords k * n) t1 t2)
    (hl : t0.l ≤ t1.l) (hl' : t1.l ≤ t2.l) (hr : t0.r ≤ t1.r) (hr' : t1.r ≤ t2.r) :
    ListFresh k W' lb rb o0 (n + 1) t0 t2 := by
  have hold : ∀ i, i < n → FreshBlk k W' lb rb (o0 + blockWords k * i) t0 t1 := fun i hi =>
    FreshBlk.congr (fun j hj => by
      have e : o0 + blockWords k * i + j = o0 + (blockWords k * i + j) := by omega
      rw [e, hw _ (by
        have : blockWords k * i + blockWords k ≤ blockWords k * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        omega)]) (h.1 i hi)
  have hold2 : ∀ i i', i < n → i' < n → i ≠ i' → ∀ f ∈ natFields k, ∀ f' ∈ natFields k,
      WinApart (wOff W' lb (o0 + blockWords k * i + f)) (wn W' (o0 + blockWords k * i + f + 1))
        (wOff W' lb (o0 + blockWords k * i' + f')) (wn W' (o0 + blockWords k * i' + f' + 1)) := by
    intro i i' hi hi' hne f hf f' hf'
    have := ListFresh.apart (W := W) h hi hi' hf hf' (Or.inl hne)
    have e1 : wOff W' lb (o0 + blockWords k * i + f) = wOff W lb (o0 + blockWords k * i + f) := by
      unfold wOff
      rw [show o0 + blockWords k * i + f = o0 + (blockWords k * i + f) by omega, hw _ (by
        have := natFields_lt hf
        have : blockWords k * i + blockWords k ≤ blockWords k * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        omega)]
    have e2 : wn W' (o0 + blockWords k * i + f + 1) = wn W (o0 + blockWords k * i + f + 1) := by
      unfold wn
      rw [show o0 + blockWords k * i + f + 1 = o0 + (blockWords k * i + f + 1) by omega, hw _ (by
        have := natFields_lt hf
        have : blockWords k * i + blockWords k ≤ blockWords k * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        omega)]
    have e3 : wOff W' lb (o0 + blockWords k * i' + f') = wOff W lb (o0 + blockWords k * i' + f') := by
      unfold wOff
      rw [show o0 + blockWords k * i' + f' = o0 + (blockWords k * i' + f') by omega, hw _ (by
        have := natFields_lt hf'
        have : blockWords k * i' + blockWords k ≤ blockWords k * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
        omega)]
    have e4 : wn W' (o0 + blockWords k * i' + f' + 1) = wn W (o0 + blockWords k * i' + f' + 1) := by
      unfold wn
      rw [show o0 + blockWords k * i' + f' + 1 = o0 + (blockWords k * i' + f' + 1) by omega, hw _ (by
        have := natFields_lt hf'
        have : blockWords k * i' + blockWords k ≤ blockWords k * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
        omega)]
    rw [e1, e2, e3, e4]; exact this
  have hold3 : k = 3 → ∀ i i', i < n → i' < n → i ≠ i' →
      WinApart (wOff W' rb (o0 + blockWords k * i + 12)) (4 * wn W' (o0 + blockWords k * i + 13))
        (wOff W' rb (o0 + blockWords k * i' + 12)) (4 * wn W' (o0 + blockWords k * i' + 13)) := by
    intro hk i i' hi hi' hne
    have hlt : ∀ i, i < n → ∀ j, j < blockWords k → blockWords k * i + j < blockWords k * n := fun i hi j hj => by
      have : blockWords k * i + blockWords k ≤ blockWords k * n := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega
    have h13 : 13 < blockWords k := hk ▸ rec_lt
    have g : ∀ i, i < n → ∀ j, j < blockWords k →
        W'.getD (o0 + blockWords k * i + j) 0#64 = W.getD (o0 + blockWords k * i + j) 0#64 := fun i hi j hj => by
      rw [show o0 + blockWords k * i + j = o0 + (blockWords k * i + j) by omega, hw _ (hlt i hi j hj)]
    have := h.2.2 hk i i' hi hi' hne
    unfold wOff wn
    rw [g i hi 12 (by omega), g i hi 13 h13, g i' hi' 12 (by omega), g i' hi' 13 h13]
    exact this
  refine ⟨fun i hi => ?_, fun i i' hi hi' hne f hf f' hf' => ?_, fun hk i i' hi hi' hne => ?_⟩
  · by_cases hin : i < n
    · exact (hold i hin).mono (Nat.le_refl _) hl' (Nat.le_refl _) hr'
    · have : i = n := by omega
      subst this
      exact hb.mono hl (Nat.le_refl _) hr (Nat.le_refl _)
  · by_cases hin : i < n
    · by_cases hin' : i' < n
      · exact hold2 i i' hin hin' hne f hf f' hf'
      · have : i' = n := by omega
        subst this
        exact WinApart.of_sep ((hold i hin).1 f hf) (hb.1 f' hf') (Or.inl (Nat.le_refl _))
    · have : i = n := by omega
      subst this
      have hin' : i' < i := by omega
      exact WinApart.of_sep (hb.1 f hf) ((hold i' hin').1 f' hf') (Or.inr (Nat.le_refl _))
  · by_cases hin : i < n
    · by_cases hin' : i' < n
      · exact hold3 hk i i' hin hin' hne
      · have : i' = n := by omega
        subst this
        exact WinApart.of_sep ((hold i hin).2.2 hk) (hb.2.2 hk) (Or.inl (Nat.le_refl _))
    · have : i = n := by omega
      subst this
      have hin' : i' < i := by omega
      exact WinApart.of_sep (hb.2.2 hk) ((hold i' hin').2.2 hk) (Or.inr (Nat.le_refl _))

/-- A list's freshness reads only its blocks' words. -/
theorem ListFresh.congr {k : Nat} {W W' : List (BitVec 64)} {lb rb : BitVec 64} {o0 n : Nat} {t0 t1 : Tops}
    (hw : ∀ j, j < blockWords k * n → W'.getD (o0 + j) 0#64 = W.getD (o0 + j) 0#64)
    (h : ListFresh k W lb rb o0 n t0 t1) : ListFresh k W' lb rb o0 n t0 t1 := by
  have hlt : ∀ i, i < n → ∀ j, j < blockWords k → blockWords k * i + j < blockWords k * n := fun i hi j hj => by
    have : blockWords k * i + blockWords k ≤ blockWords k * n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega
  have g : ∀ i, i < n → ∀ j, j < blockWords k →
      W'.getD (o0 + blockWords k * i + j) 0#64 = W.getD (o0 + blockWords k * i + j) 0#64 := fun i hi j hj => by
    rw [show o0 + blockWords k * i + j = o0 + (blockWords k * i + j) by omega, hw _ (hlt i hi j hj)]
  refine ⟨fun i hi => FreshBlk.congr (g i hi) (h.1 i hi), fun i i' hi hi' hne f hf f' hf' => ?_,
    fun hk i i' hi hi' hne => ?_⟩
  · have := h.2.1 i i' hi hi' hne f hf f' hf'
    have l1 := natFields_lt hf
    have l2 := natFields_lt hf'
    unfold wOff wn at this ⊢
    rw [g i hi f (by omega), show o0 + blockWords k * i + f + 1 = o0 + blockWords k * i + (f + 1) by omega,
      g i hi (f + 1) l1, g i' hi' f' (by omega),
      show o0 + blockWords k * i' + f' + 1 = o0 + blockWords k * i' + (f' + 1) by omega, g i' hi' (f' + 1) l2]
    rw [show o0 + blockWords k * i + f + 1 = o0 + blockWords k * i + (f + 1) by omega,
      show o0 + blockWords k * i' + f' + 1 = o0 + blockWords k * i' + (f' + 1) by omega] at this
    exact this
  · have h13 : 13 < blockWords k := hk ▸ rec_lt
    have := h.2.2 hk i i' hi hi' hne
    unfold wOff wn at this ⊢
    rw [g i hi 12 (by omega), g i hi 13 h13, g i' hi' 12 (by omega), g i' hi' 13 h13]
    exact this

/-! ## The IND block: three lists -/

theorem bw1 : blockWords 1 = 20 := by decide
theorem bw2 : blockWords 2 = 10 := by decide
theorem bw3 : blockWords 3 = 15 := by decide

/-- One of three things by the list kind (1 TYPE, 2 CTOR, else REC). -/
def selK {α : Type} (k : Nat) (a b c : α) : α := if k = 1 then a else if k = 2 then b else c

/-- The list of a field (1 TYPE, 2 CTOR, 3 REC), its block's index in the list, its pointer's block word. -/
def fieldKd : IndField → Nat
  | .tA _ | .tC _ | .tL _ => 1
  | .cL _ => 2
  | .rA _ | .rL _ => 3

def fieldIx : IndField → Nat
  | .tA i | .tC i | .tL i => i
  | .cL c => c
  | .rA r | .rL r => r

def fieldFd : IndField → Nat
  | .tA _ => 1
  | .tC _ => 3
  | .tL _ => 8
  | .cL _ => 4
  | .rA _ => 1
  | .rL _ => 5

theorem field_q_eq (s : IndField) (o oc or : Nat) :
    s.q o oc or = selK (fieldKd s) o oc or + blockWords (fieldKd s) * (fieldIx s) + (fieldFd s) := by
  cases s <;> simp [IndField.q, fieldKd, fieldIx, fieldFd, selK, bw1, bw2, bw3]

theorem field_fd_mem (s : IndField) : (fieldFd s) ∈ natFields (fieldKd s) := by
  cases s <;> simp [fieldFd, fieldKd, natFields]

theorem field_ok_iff (s : IndField) (nt nc nr : Nat) : s.ok nt nc nr ↔ (fieldIx s) < selK (fieldKd s) nt nc nr := by
  cases s <;> simp [IndField.ok, fieldIx, fieldKd, selK]

theorem field_kd_cases (s : IndField) : (fieldKd s) = 1 ∨ (fieldKd s) = 2 ∨ (fieldKd s) = 3 := by
  cases s <;> simp [fieldKd]

theorem field_ext {s s' : IndField} (h1 : (fieldKd s) = (fieldKd s')) (h2 : (fieldIx s) = (fieldIx s')) (h3 : (fieldFd s) = (fieldFd s')) : s = s' := by
  cases s <;> cases s' <;> simp_all [fieldKd, fieldIx, fieldFd]

/-- **`IndApart` from the three lists' freshness**: TYPE blocks at `ot`, CTOR blocks at `oc`, REC blocks at `or`
of INDBUF, their block ranges apart, their LISTBUF ranges `[T0.l, T1.l)`, `[C0.l, C1.l)`, `[R0.l, R1.l)` apart. -/
theorem indApart_of {W : List (BitVec 64)} {lb rb : BitVec 64} {ot oc or nt nc nr : Nat} {T0 T1 C0 C1 R0 R1 : Tops}
    (hT : ListFresh 1 W lb rb ot nt T0 T1) (hC : ListFresh 2 W lb rb oc nc C0 C1)
    (hR : ListFresh 3 W lb rb or nr R0 R1)
    (htc : ot + 20 * nt ≤ oc ∨ oc + 10 * nc ≤ ot) (htr : ot + 20 * nt ≤ or ∨ or + 15 * nr ≤ ot)
    (hcr : oc + 10 * nc ≤ or ∨ or + 15 * nr ≤ oc)
    (lTC : T1.l ≤ C0.l ∨ C1.l ≤ T0.l) (lTR : T1.l ≤ R0.l ∨ R1.l ≤ T0.l) (lCR : C1.l ≤ R0.l ∨ R1.l ≤ C0.l) :
    IndApart W lb rb ot oc or nt nc nr := by
  have LFk : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 →
      ListFresh k W lb rb (selK k ot oc or) (selK k nt nc nr) (selK k T0 C0 R0) (selK k T1 C1 R1) := by
    rintro k (rfl | rfl | rfl)
    · simpa [selK] using hT
    · simpa [selK] using hC
    · simpa [selK] using hR
  have SEPk : ∀ k k', (k = 1 ∨ k = 2 ∨ k = 3) → (k' = 1 ∨ k' = 2 ∨ k' = 3) → k ≠ k' →
      (selK k T1 C1 R1).l ≤ (selK k' T0 C0 R0).l ∨ (selK k' T1 C1 R1).l ≤ (selK k T0 C0 R0).l := by
    rintro k k' (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> simp [selK] at hne ⊢ <;> omega
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j h1 h2 => ?_, ?_, ?_⟩
  · unfold IndWin at h1 h2; omega
  · unfold IndWin at h1 h2; omega
  · unfold IndWin at h1 h2; omega
  · intro s s' hs hs' hne
    have eo : ∀ s : IndField, s.off W lb ot oc or = wOff W lb (s.q ot oc or) := fun _ => rfl
    have el : ∀ s : IndField, s.len W ot oc or = wn W (s.q ot oc or + 1) := fun _ => rfl
    rw [eo, el, eo, el, field_q_eq, field_q_eq]
    rw [field_ok_iff] at hs hs'
    by_cases hk : (fieldKd s) = (fieldKd s')
    · have hs'' : (fieldIx s') < selK (fieldKd s) nt nc nr := hk ▸ hs'
      have hf' : (fieldFd s') ∈ natFields (fieldKd s) := hk ▸ (field_fd_mem s')
      have hne' : (fieldIx s) ≠ (fieldIx s') ∨ (fieldFd s) ≠ (fieldFd s') := by
        by_cases h2 : (fieldIx s) = (fieldIx s')
        · exact Or.inr (fun h3 => hne (field_ext hk h2 h3))
        · exact Or.inl h2
      rw [← hk]
      exact (LFk (fieldKd s) (field_kd_cases s)).apart hs hs'' (field_fd_mem s) hf' hne'
    · exact WinApart.of_sep ((LFk _ (field_kd_cases s)).win hs (field_fd_mem s)) ((LFk _ (field_kd_cases s')).win hs' (field_fd_mem s'))
        (SEPk _ _ (field_kd_cases s) (field_kd_cases s') hk)
  · intro r r' hr hr' hne
    have := hR.2.2 rfl r r' hr hr' hne
    rw [bw3] at this
    unfold indRulesOff indRulesCnt
    exact this

def IndApartAt (lr : List (BitVec 64)) (c : Cells) (d : DeclRec) : Prop :=
  ∀ (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec), d = .ind ts cs rs → ∀ ot oc oR,
    ListIn c.IA.b c.IA.n 20 (lr.getD 2 0#64) (lr.getD 3 0#64) ot →
    ListIn c.IA.b c.IA.n 10 (lr.getD 4 0#64) (lr.getD 5 0#64) oc →
    ListIn c.IA.b c.IA.n 15 (lr.getD 6 0#64) (lr.getD 7 0#64) oR →
    IndApart c.IA.W c.LA.b c.RA.b ot oc oR ts.length cs.length rs.length

theorem IndApartAt_def (lr : List (BitVec 64)) (c : Cells) (d : DeclRec) :
    IndApartAt lr c d = ∀ (ts : List IndTypeRec) (cs : List IndCtorRec) (rs : List IndRecRec), d = .ind ts cs rs → ∀ ot oc oR,
      ListIn c.IA.b c.IA.n 20 (lr.getD 2 0#64) (lr.getD 3 0#64) ot →
      ListIn c.IA.b c.IA.n 10 (lr.getD 4 0#64) (lr.getD 5 0#64) oc →
      ListIn c.IA.b c.IA.n 15 (lr.getD 6 0#64) (lr.getD 7 0#64) oR →
      IndApart c.IA.W c.LA.b c.RA.b ot oc oR ts.length cs.length rs.length := by
  rw [IndApartAt]

end ConLecheX86.Prove.F1.Obj
