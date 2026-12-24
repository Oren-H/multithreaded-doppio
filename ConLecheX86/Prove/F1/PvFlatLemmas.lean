-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
namespace ConLecheX86.Prove.F1.PvFlatL

/-- The sum of `g` over `0, ..., i - 1`. -/
def psum (g : Nat → Nat) (i : Nat) : Nat := ((List.range i).map g).sum

theorem psum_zero (g : Nat → Nat) : psum g 0 = 0 := by simp [psum]

theorem psum_succ (g : Nat → Nat) (i : Nat) : psum g (i + 1) = psum g i + g i := by
  simp [psum, List.range_succ, List.map_append, List.sum_append]

theorem psum_mono (g : Nat → Nat) {i n : Nat} (h : i ≤ n) : psum g i ≤ psum g n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · have := ih (by omega); rw [psum_succ]; omega
    · have : i = n + 1 := by omega
      subst this; exact Nat.le_refl _

theorem psum_const (c i : Nat) : psum (fun _ => c) i = c * i := by
  induction i with
  | zero => simp [psum]
  | succ i ih => rw [psum_succ, ih, Nat.mul_succ]

theorem getD_app_left {α : Type} (l l' : List α) (d : α) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l l' : List α) (d : α) (i : Nat) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The length of a list made piece by piece. -/
theorem flatMap_range_length {α : Type} (f : Nat → List α) (g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → (f i).length = g i) : ((List.range n).flatMap f).length = psum g n := by
  induction n with
  | zero => simp [psum]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => h i (by omega)), psum_succ]
    simp [h n (by omega)]

/-- Entry `j` of piece `i`, in a list made piece by piece. -/
theorem flatMap_range_getD {α : Type} (f : Nat → List α) (g : Nat → Nat) (d : α) (n i j : Nat)
    (h : ∀ i, i < n → (f i).length = g i) (hi : i < n) (hj : j < g i) :
    ((List.range n).flatMap f).getD (psum g i + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hA := flatMap_range_length f g n (fun i hi => h i (by omega))
    rcases Nat.lt_or_ge i n with h' | h'
    · have hle : psum g (i + 1) ≤ psum g n := psum_mono g (by omega)
      rw [psum_succ] at hle
      rw [getD_app_left _ _ _ _ (by omega)]
      exact ih (fun i hi => h i (by omega)) h'
    · have e : i = n := by omega
      subst e
      rw [getD_app_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
      simp

/-- Entry `j` of a slice `(ws.drop o).take c`. -/
theorem getD_take_drop {α : Type} (ws : List α) (d : α) (o c j : Nat) (hj : j < c) :
    ((ws.drop o).take c).getD j d = ws.getD (o + j) d := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem length_take_drop {α : Type} (ws : List α) (o c : Nat) (h : o + c ≤ ws.length) :
    ((ws.drop o).take c).length = c := by
  simp; omega

/-- Pairs written one by one: the list of the first `k` pairs, then the rest of `W` from `2 k`. -/
def pairsAt {α : Type} (pr : Nat → α × α) (W : List α) (k : Nat) : List α :=
  ((List.range k).flatMap fun k => [(pr k).1, (pr k).2]) ++ W.drop (2 * k)

theorem pairsAt_zero {α : Type} (pr : Nat → α × α) (W : List α) : pairsAt pr W 0 = W := by
  simp [pairsAt]

theorem pairs_length {α : Type} (pr : Nat → α × α) (k : Nat) :
    ((List.range k).flatMap fun k => [(pr k).1, (pr k).2]).length = 2 * k := by
  rw [flatMap_range_length _ (fun _ => 2) k (fun _ _ => rfl), psum_const]

theorem pairsAt_length {α : Type} (pr : Nat → α × α) (W : List α) (k : Nat) (h : 2 * k ≤ W.length) :
    (pairsAt pr W k).length = W.length := by
  simp only [pairsAt, List.length_append, pairs_length, List.length_drop]; omega

/-- Writing pair `k` (two stores) gives the list of `k + 1` pairs. -/
theorem pairsAt_step {α : Type} (pr : Nat → α × α) (W : List α) (k : Nat) (h : 2 * k + 2 ≤ W.length) :
    ((pairsAt pr W k).set (2 * k) (pr k).1).set (2 * k + 1) (pr k).2 = pairsAt pr W (k + 1) := by
  have hl := pairs_length pr k
  simp only [pairsAt]
  rw [List.set_append, ite_eq_right (by omega), List.set_append, ite_eq_right (by omega), hl, Nat.sub_self,
    show 2 * k + 1 - 2 * k = 1 by omega, List.drop_eq_getElem_cons (by omega : 2 * k < W.length),
    List.drop_eq_getElem_cons (by omega : 2 * k + 1 < W.length)]
  simp only [List.set_cons_zero, List.set_cons_succ, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]

/-- Word `2 p` of the pairs is the first of pair `p`. -/
theorem pairsAt_getD {α : Type} (pr : Nat → α × α) (W : List α) (d : α) (k p : Nat) (hp : p < k) :
    (pairsAt pr W k).getD (2 * p) d = (pr p).1 := by
  simp only [pairsAt]
  rw [getD_app_left _ _ _ _ (by rw [pairs_length]; omega)]
  have := flatMap_range_getD (fun k => [(pr k).1, (pr k).2]) (fun _ => 2) d k p 0 (fun _ _ => rfl) hp
    (by omega)
  rw [psum_const, Nat.add_zero] at this
  rw [this]; rfl

/-- No repeats, from every pair compared. -/
theorem nodup_of_getD {α : Type} (l : List α) (d : α)
    (h : ∀ p q, p < q → q < l.length → l.getD p d ≠ l.getD q d) : l.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro p q hp hq hpq
  have := h p q hpq hq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq,
    Option.getD_some] at this
  exact this

end ConLecheX86.Prove.F1.PvFlatL
