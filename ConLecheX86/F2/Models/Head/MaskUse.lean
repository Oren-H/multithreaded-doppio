module

public import ConLecheX86.F2.Models.Head.MaskH
public import ConLecheX86.F2.Models.Head.MaskPure
public import ConLecheX86.M3c.Link.Readers
public import ConLecheX86.M3k.MaskRen
import ConLecheX86.F2.Models.Head.ForceLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.M3c

/-! ## The row as a number -/

theorem row_base (r : List Nat) (b : Nat) : r.foldr (fun j n => j + 16 * n) b = r.foldr (fun j n => j + 16 * n) 0 + 16 ^ r.length * b := by
  induction r with
  | nil => simp
  | cons j r ih => simp only [List.foldr_cons, List.length_cons, ih]; rw [Nat.pow_succ]; grind

theorem row_digit : ∀ (r : List Nat) (b : Nat), (∀ j ∈ r, j < 16) → ∀ i (h : i < r.length), r.foldr (fun j n => j + 16 * n) b / 16 ^ i % 16 = r[i]
  | j :: r, b, hr, 0, _ => by
    have := hr j (by simp)
    simp only [List.foldr_cons, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
  | j :: r, b, hr, i + 1, h => by
    have h1 := hr j (by simp)
    have ih := row_digit r b (fun x hx => hr x (by simp [hx])) i (by simpa using h)
    simp only [List.foldr_cons, List.getElem_cons_succ]
    rw [Nat.pow_succ, Nat.mul_comm (16 ^ i) 16, ← Nat.div_div_eq_div_mul, show (j + 16 * r.foldr (fun j n => j + 16 * n) b) / 16 = r.foldr (fun j n => j + 16 * n) b by omega]
    exact ih

theorem row_lt : ∀ (r : List Nat), (∀ j ∈ r, j < 16) → r.foldr (fun j n => j + 16 * n) 0 < 16 ^ r.length
  | [], _ => by simp
  | j :: r, hr => by
    have h1 := hr j (by simp)
    have ih := row_lt r (fun x hx => hr x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]; omega

/-- **A row comes back from its number**, whatever number `m` of arguments stands above it. -/
theorem rowR_word {r : List Nat} {m : Nat} (hr : ∀ j ∈ r, j < 16) (hl : r.length ≤ 6) : rowR (rowW r + m * 2 ^ 27) = some r := by
  have hlt := row_lt r hr
  have h6 : 16 ^ r.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) hl
  have e6 : (16 : Nat) ^ 6 = 2 ^ 24 := by decide
  have hc : (rowW r + m * 2 ^ 27) / 2 ^ 24 % 8 = r.length := by unfold rowW; omega
  unfold rowR
  rw [hc, ite_eq_right (by omega)]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hs : 16 ^ r.length * 16 ^ (6 - r.length) = 2 ^ 24 := by rw [← Nat.pow_add, show r.length + (6 - r.length) = 6 by omega, e6]
  have hb : rowW r + m * 2 ^ 27 = r.foldr (fun j n => j + 16 * n) (16 ^ (6 - r.length) * (r.length + 8 * m)) := by
    rw [row_base, ← Nat.mul_assoc, hs]; unfold rowW; omega
  rw [hb]
  exact row_digit r _ hr i h2

theorem rowW_lt {r : List Nat} (hr : ∀ j ∈ r, j < 16) (hl : r.length ≤ 6) : rowW r < 2 ^ 27 := by
  have hlt := row_lt r hr
  have h6 : 16 ^ r.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) hl
  have e6 : (16 : Nat) ^ 6 = 2 ^ 24 := by decide
  unfold rowW; omega

theorem rowR_none (m : Nat) : rowR (maskNone + m * 2 ^ 27) = none := by
  unfold rowR maskNone
  rw [ite_eq_left (by omega)]

/-! ## The word -/

variable {P : Env} {fe : EnvV} {s₀ : RState}

/-- **`proj_mask`'s row is right.** -/
theorem projMaskH_runs {w m d : Nat} {W : Expr} (henv : EnvWF P) (hwW : Expr.WScoped d W) (hs : KOKL P P fe s₀) (hW : s₀.store.decodeE w = some W) (hm1 : 1 ≤ m) (hm : m ≤ 16)
    (hwalk : ∀ s, KOKL P P fe s → s.store = s₀.store → s₀.store.lbr w = 0 → Runs P P fe s (maskWalkH fe w m) (fun _ r => r.1 = true → MaskRow P W m r.2.row)) :
    Runs P P fe s₀ (projMaskH fe w m) (fun _ x => ∀ r, rowR x = some r → MaskRow P W m r) := by
  have hno : ∀ {s : RState} (_ : KOKL P P fe s), Runs P P fe s (pure maskNone) (fun _ x => ∀ r, rowR x = some r → MaskRow P W m r) := fun hs =>
    Runs.pure' hs fun r hr => by rw [show maskNone = maskNone + 0 * 2 ^ 27 by simp, rowR_none] at hr; cases hr
  unfold projMaskH
  refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun st hst => ?_
  cases hst
  dsimp only
  by_cases hit : (s₀.hm.mask.getD (maskIx w m) 0#64).toNat % 2 ^ 32 = w ∧ (s₀.hm.mask.getD (maskIx w m) 0#64).toNat / 2 ^ 59 = m
  · rw [ite_eq_left hit]
    obtain ⟨h1, h2⟩ := hit
    refine Runs.pure' hs fun r hr => ?_
    have hmem : s₀.hm.mask.getD (maskIx w m) 0#64 ∈ s₀.hm.mask := by
      rw [List.getD_eq_getElem?_getD] at h2 ⊢
      cases hg : s₀.hm.mask[maskIx w m]? with
      | none => rw [hg] at h2; simp at h2; omega
      | some x => exact List.mem_of_getElem? hg
    rcases hs.maskOK _ hmem s₀.store.ctx with h0 | ⟨W', hW', -, hrow⟩
    · rw [h0] at h2; simp at h2; omega
    · rw [show (s₀.store.withCtx s₀.store.ctx) = s₀.store from rfl, h1, hW] at hW'; cases hW'
      have := hrow r hr ⟨d, hwW⟩
      rwa [h2] at this
  rw [ite_eq_right hit]
  refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun l hl => ?_
  cases hl
  by_cases h0 : s₀.store.lbr w ≠ 0
  · rw [ite_eq_left h0]; exact hno hs
  rw [ite_eq_right h0]
  refine Runs.bind_read (fun _ _ h => by cases h; rfl) fun st hst => ?_
  cases hst
  by_cases hroom : s₀.hm.room < maskArea
  · rw [ite_eq_left hroom]; exact hno hs
  rw [ite_eq_right hroom]
  refine Runs.bind (Q := fun _ _ => True) (s₀ := s₀) (fun _ s' h => by cases h; exact ⟨hs.hm _ rfl, Store.Ext.refl _, trivial⟩) fun _ s₀' h₀ hs₀' _ _ => ?_
  cases h₀
  refine Runs.bind (hwalk _ hs₀' rfl (by omega)) fun bw s₁' _ hs₁' x₁' hbw => ?_
  refine Runs.bind (Q := fun _ _ => True) (s₀ := s₁') (fun _ s' h => by cases h; exact ⟨hs₁'.hm _ rfl, Store.Ext.refl _, trivial⟩) fun _ s₁ h₁ hs₁ _ _ => ?_
  have x₁ : s₀.store.Ext s₁.store := by cases h₁; exact x₁'
  clear h₁
  obtain ⟨b, v⟩ := bw
  dsimp only at hbw ⊢
  by_cases hq : (!b && v.wait) = true
  · rw [ite_eq_left hq]; exact hno hs₁
  rw [ite_eq_right hq]
  have hy : ∀ r, rowR ((if b then rowW v.row else maskNone) + m * 2 ^ 27) = some r → MaskRow P W m r := by
    intro r hr
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; rw [rowR_none] at hr; cases hr
    | true =>
      have h := hbw rfl
      simp only [↓reduceIte] at hr
      rw [rowR_word (fun j hj => Nat.lt_of_lt_of_le (h.lt j hj) hm) h.len] at hr
      cases hr; exact h
  have hlt : (if b then rowW v.row else maskNone) < 2 ^ 27 := by
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, maskNone]; omega
    | true => simp only [↓reduceIte]; exact rowW_lt (fun j hj => Nat.lt_of_lt_of_le ((hbw rfl).lt j hj) hm) (hbw rfl).len
  have hy32 : (if b then rowW v.row else maskNone) + m * 2 ^ 27 < 2 ^ 32 := by omega
  have hy27 : ((if b then rowW v.row else maskNone) + m * 2 ^ 27) / 2 ^ 27 = m := by omega
  generalize (if b then rowW v.row else maskNone) + m * 2 ^ 27 = y at hy hy32 hy27
  intro r s' hr
  rw [show ∀ (f : RState → RState), ((modify f : RM PUnit) >>= fun _ => (pure y : RM Nat)) s₁ = .ok (y, f s₁) from fun _ => rfl] at hr
  cases hr
  have hW₁ := decodeE_ext x₁ hW
  have hw : (w : Nat) < 4294967296 := (dec_bounds hs₁.wf hW₁).2
  dsimp only
  by_cases hb : s₁.store.resBit w = true
  · rw [ite_eq_left hb]
    refine ⟨hs₁.words _ fun x hx G => ?_, Store.Ext.refl _, hy⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hs₁.maskOK x hx G
    · have hn : (BitVec.ofNat 64 (y * 2 ^ 32 + w)).toNat = y * 2 ^ 32 + w := by rw [BitVec.toNat_ofNat]; omega
      have hd : (s₁.store.withCtx s₁.store.ctx).decodeE ((BitVec.ofNat 64 (y * 2 ^ 32 + w)).toNat % 2 ^ 32) = some W := by
        rw [hn, show (y * 2 ^ 32 + w) % 2 ^ 32 = w by omega]; exact hW₁
      refine MaskWordOK.ctx henv hs₁.wf hd hwW (.inr ⟨W, hd, hs₁.res_of_bit hb hW₁, fun r hr _ => ?_⟩) G
      · rw [hn, show (y * 2 ^ 32 + w) / 2 ^ 32 = y by omega] at hr
        rw [hn, show (y * 2 ^ 32 + w) / 2 ^ 59 = m by omega]
        exact hy r hr
  · rw [ite_eq_right hb]
    exact ⟨hs₁, Store.Ext.refl _, hy⟩

end ConLecheX86.Link.Head
