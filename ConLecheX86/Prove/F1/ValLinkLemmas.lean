-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.Prove.F1.Blocks

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1.ValLink

open ConLecheX86.Prove.F1

/-! ## `Except`: results that a computation gets -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- `M` succeeds with a result that satisfies `Q`. -/
def Gets {ε γ : Type} (M : Except ε γ) (Q : γ → Prop) : Prop := ∃ r, M = .ok r ∧ Q r

theorem gets_bind_ok {ε α γ : Type} {m : Except ε α} {a : α} {k : α → Except ε γ} {Q : γ → Prop}
    (hm : m = .ok a) (hk : Gets (k a) Q) : Gets (m >>= k) Q := by
  rw [hm]; exact hk

theorem bind_ok_eq {ε α γ : Type} {m : Except ε α} {a : α} {k : α → Except ε γ} {r : Except ε γ}
    (hm : m = .ok a) (hk : k a = r) : (m >>= k) = r := by
  rw [hm]; exact hk

theorem gets_bind {ε α γ : Type} {m : Except ε α} {P : α → Prop} {k : α → Except ε γ} {Q : γ → Prop}
    (hm : Gets m P) (hk : ∀ a, P a → Gets (k a) Q) : Gets (m >>= k) Q := by
  obtain ⟨a, hma, hPa⟩ := hm
  rw [hma]; exact hk a hPa

/-- **A loop over a list in `Except`, under an invariant** `I` indexed by the number of elements done. -/
theorem gets_forIn {ε α β : Type} {f : α → β → Except ε (ForInStep β)} :
    ∀ {xs : List α} {b : β} (I : Nat → β → Prop), I 0 b →
    (∀ i (hi : i < xs.length) s, I i s → Gets (f xs[i] s) (fun r => ∃ s', r = .yield s' ∧ I (i + 1) s')) →
    Gets (forIn xs b f) (I xs.length)
  | [], b, I, h0, _ => ⟨b, rfl, h0⟩
  | x :: xs, b, I, h0, hs => by
    obtain ⟨r, hf, s1, hr, hI⟩ := hs 0 (by simp) b h0
    subst hr
    rw [List.forIn_cons]
    simp only [List.getElem_cons_zero] at hf
    rw [hf, ok_bind]
    exact gets_forIn (fun i s => I (i + 1) s) hI (fun i hi s hIs => by
      have := hs (i + 1) (by simp; omega) s hIs
      simpa using this)

/-- A loop with no state whose every step yields. -/
theorem forIn_unit_ok {ε α : Type} {f : α → PUnit.{1} → Except ε (ForInStep PUnit.{1})} {xs : List α}
    (h : ∀ i (hi : i < xs.length), f xs[i] PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  obtain ⟨r, hr, _⟩ := gets_forIn (f := f) (xs := xs) (b := PUnit.unit) (fun _ _ => True) trivial
    (fun i hi s _ => ⟨_, h i hi, PUnit.unit, rfl, trivial⟩)
  rw [hr]

/-- A `mapM` in `Except` whose every call succeeds. -/
theorem mapM_ok {ε α β : Type} {f : α → Except ε β} : ∀ {xs : List α} (g : Nat → β),
    (∀ i (hi : i < xs.length), f xs[i] = .ok (g i)) → xs.mapM f = .ok ((List.range xs.length).map g)
  | [], g, _ => rfl
  | x :: xs, g, h => by
    have h0 : f x = .ok (g 0) := h 0 (by simp)
    have ih := mapM_ok (xs := xs) (fun i => g (i + 1)) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa using this)
    rw [List.mapM_cons, h0, ok_bind, ih, ok_bind]
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def, pure_ok]

/-- `lk` on a bound index. -/
theorem lk_of {a : Array Handle} {i : Nat} {h : Handle} (e : a[i]? = some h) : lk a i = .ok h := by
  unfold lk; rw [e]

/-! ## Sums over `List.range` and `flatMap` by index -/

/-- The running sum of `c` over the first `n` indices. -/
abbrev S (c : Nat → Nat) (n : Nat) : Nat := ((List.range n).map c).sum

theorem S_succ (c : Nat → Nat) (n : Nat) : S c (n + 1) = S c n + c n := by
  simp [S, List.range_succ, List.sum_append]

theorem S_mono (c : Nat → Nat) {i n : Nat} (h : i ≤ n) : S c i ≤ S c n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h1 | h1
    · have := ih (by omega); rw [S_succ]; omega
    · have : i = n + 1 := by omega
      subst this; exact Nat.le_refl _

theorem S_lt (c : Nat → Nat) {i n : Nat} (h : i < n) : S c i + c i ≤ S c n := by
  rw [← S_succ]; exact S_mono c h

theorem S_const (v n : Nat) : S (fun _ => v) n = v * n := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ, ih, Nat.mul_succ]

theorem length_flatMap_range {β : Type} (F : Nat → List β) (c : Nat → Nat) {n : Nat}
    (hc : ∀ i, i < n → (F i).length = c i) : ((List.range n).flatMap F).length = S c n := by
  rw [List.length_flatMap]
  unfold S
  congr 1
  apply List.map_congr_left
  intro i hi
  exact hc i (List.mem_range.mp hi)

/-- **Entry `S c i + j` of a `flatMap` over `range`** is entry `j` of the `i`-th list. -/
theorem getD_flatMap_range {β : Type} (F : Nat → List β) (c : Nat → Nat) (d : β) :
    ∀ {n : Nat}, (∀ i, i < n → (F i).length = c i) → ∀ {i j : Nat}, i < n → j < c i →
    ((List.range n).flatMap F).getD (S c i + j) d = (F i).getD j d
  | 0, _, i, j, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, hc, i, j, hi, hj => by
    rw [List.range_succ, List.flatMap_append]
    have hlen := length_flatMap_range F c (n := n) (fun i hi => hc i (by omega))
    rcases Nat.lt_or_ge i n with h1 | h1
    · have hlt : S c i + j < ((List.range n).flatMap F).length := by
        rw [hlen]; have := S_lt c h1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_range F c d (fun i hi => hc i (by omega)) h1 hj
    · have : i = n := by omega
      subst this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
      simp [List.getD_eq_getElem?_getD]

/-- The words `[a, a + c)` of a word list, as numbers. -/
theorem map_toNat_take_drop (LW : List (BitVec 64)) (a c : Nat) (h : a + c ≤ LW.length) :
    ((LW.drop a).take c).map BitVec.toNat = (List.range c).map (fun j => wn LW (a + j)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < c := by simpa using h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range, wn,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + i < LW.length by omega), Option.getD_some]

/-! ## `lastIdx` and the last index of a name -/

theorem foldl_last_mem {β : Type} [DecidableEq β] (G : Nat → β) (w : β) :
    ∀ (L : List Nat) (acc : Option Nat) (y : Nat),
    L.foldl (fun acc y => if G y = w then some y else acc) acc = some y → y ∈ L ∨ acc = some y
  | [], acc, y, h => Or.inr h
  | x :: L, acc, y, h => by
    rw [List.foldl_cons] at h
    rcases foldl_last_mem G w L _ y h with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · by_cases hx : G x = w
      · simp only [hx, ↓reduceIte] at h1; cases h1; exact Or.inl (List.mem_cons_self ..)
      · simp only [hx, ↓reduceIte] at h1; exact Or.inr h1

/-- `lastIdx` of the names `(G y).toNat` of a `range`: the last index whose word is `w`. -/
theorem lastIdx_map_range (G : Nat → BitVec 64) (w : BitVec 64) : ∀ c : Nat,
    lastIdx ((List.range c).map fun y => (G y).toNat) w.toNat =
      (List.range c).foldl (fun acc y => if G y = w then some y else acc) none
  | 0 => rfl
  | c + 1 => by
    have ih := lastIdx_map_range G w c
    unfold lastIdx at ih ⊢
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, List.foldl_append, ih]
    simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil,
      List.length_map, List.length_range, Nat.zero_add]
    by_cases hx : G c = w
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have : ((G c).toNat == w.toNat) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact hx (BitVec.toNat_inj.mp h)
      rw [this]; rfl

/-! ## Offsets: equal pointers into LISTBUF give equal offsets -/

theorem off_eq {lb : BitVec 64} {a b : Nat} (h : lb + BitVec.ofNat 64 (8 * a) = lb + BitVec.ofNat 64 (8 * b))
    (ha : 8 * a < 2 ^ 64) (hb : 8 * b < 2 ^ 64) : a = b := by
  rw [BitVec.add_right_inj] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  omega

/-- **A list field, looked up at `p`'s names**: the lookups succeed, and give the words at the field's offset. -/
theorem listAt_mapM {p : PState} {lb : BitVec 64} {LW : List (BitVec 64)} {ptr cnt : BitVec 64} {xs : List Nat}
    {ols : Nat} (h : ListAt (namesR p) lb LW ptr cnt xs) (hp : ptr = lb + BitVec.ofNat 64 (8 * ols))
    (hb : ols + cnt.toNat ≤ LW.length) (hlw : 8 * LW.length < 2 ^ 64) :
    xs.length = cnt.toNat ∧
    xs.mapM (lk p.names) = .ok ((List.range xs.length).map (fun j => wn LW (ols + j))) := by
  obtain ⟨hc, off, hoff, hle, hj⟩ := h
  have hoo : off = ols := off_eq (hoff.symm.trans hp) (by omega) (by omega)
  subst hoo
  refine ⟨hc.symm, mapM_ok _ (fun j hj' => lk_of (hj j hj'))⟩

end ConLecheX86.Prove.F1.ValLink
