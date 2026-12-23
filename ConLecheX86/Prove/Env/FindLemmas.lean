import ConLecheX86.Prove.Env.Base

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-! ## Words: the slot value `name | off << 32` -/

theorem fld32_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem pack_toNat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (pack x y).toNat = x + y * 2 ^ 32 := by
  unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

theorem pack_low {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : fld (pack x y) 0 32 = x := by
  unfold fld; rw [pack_toNat hx hy]; omega

theorem pack_ne_zero {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h0 : x ≠ 0) : pack x y ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [pack_toNat hx hy, BitVec.toNat_zero] at this
  omega

theorem fld_zero (lo n : Nat) : fld 0#64 lo n = 0 := by simp [fld]

theorem entName_lt (e : EnvImg) (j : Nat) : entName e j < 2 ^ 32 := fld32_lt _ _
theorem entOff_lt (e : EnvImg) (j : Nat) : entOff e j < 2 ^ 32 := fld32_lt _ _

/-! ## The probe chain -/

/-- The slots of the chain from `nm` before step `d` are full, each with another name. -/
def Visited (m : List (BitVec 64)) (nm d : Nat) : Prop :=
  ∀ i, i < d → m.getD (chain nm i) 0 ≠ 0#64 ∧ fld (m.getD (chain nm i) 0) 0 32 ≠ nm

/-- The probe stops at step `d`: the slot is empty or holds `nm`. -/
def Stop (m : List (BitVec 64)) (nm d : Nat) : Prop :=
  m.getD (chain nm d) 0 = 0#64 ∨ fld (m.getD (chain nm d) 0) 0 32 = nm

theorem chain_mod (nm d : Nat) : chain nm (d % SLOTS) = chain nm d := by
  simp only [chain, SLOTS]; omega

theorem chain_inj {nm i i' : Nat} (hi : i < SLOTS) (hi' : i' < SLOTS) (h : chain nm i = chain nm i') : i = i' := by
  simp only [chain, SLOTS] at h hi hi'; omega

/-- A probe that stops does so within one round of the table. -/
theorem stop_lt {m : List (BitVec 64)} {nm d : Nat} (hv : Visited m nm d) (hs : Stop m nm d) : d < SLOTS := by
  refine Nat.lt_of_not_le fun hge => ?_
  have hlt : d % SLOTS < d := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hge
  obtain ⟨h1, h2⟩ := hv _ hlt
  rw [chain_mod] at h1 h2
  rcases hs with h | h
  · exact h1 h
  · exact h2 h

theorem Visited.succ {m : List (BitVec 64)} {nm d : Nat} (hv : Visited m nm d)
    (h1 : m.getD (chain nm d) 0 ≠ 0#64) (h2 : fld (m.getD (chain nm d) 0) 0 32 ≠ nm) : Visited m nm (d + 1) := by
  intro i hi
  rcases Nat.lt_or_ge i d with h | h
  · exact hv i h
  · have : i = d := by omega
    subst this; exact ⟨h1, h2⟩

theorem visited_zero (m : List (BitVec 64)) (nm : Nat) : Visited m nm 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## OVLMAP after `j` pushes -/

theorem getD_set_of_lt {l : List (BitVec 64)} {s k : Nat} (v : BitVec 64) (hs : s < l.length) :
    (l.set s v).getD k 0 = if k = s then v else l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : s = k
  · subst h; simp [hs]
  · simp [h, Ne.symm h]

theorem mapAt_vals (e : EnvImg) : ∀ j s, (mapAt e j).getD s 0 = 0#64 ∨
    ∃ i, i < j ∧ (mapAt e j).getD s 0 = pack (entName e i) (entOff e i)
  | 0, s => by
    left
    simp only [mapAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | j + 1, s => by
    simp only [mapAt]
    by_cases hs : entSlot e j < (mapAt e j).length
    · rw [getD_set_of_lt _ hs]
      split
      · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩
      · rcases mapAt_vals e j s with h | ⟨i, hi, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
    · rw [List.set_eq_of_length_le (by omega)]
      rcases mapAt_vals e j s with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

def Answer (e : EnvImg) (j nm : Nat) (v : BitVec 64) : Prop :=
  (v = 0#64 ∧ ∀ i, i < j → entName e i ≠ nm) ∨
  (∃ i, i < j ∧ entName e i = nm ∧ (∀ i', i < i' → i' < j → entName e i' ≠ nm) ∧ v = pack nm (entOff e i))

theorem Answer.succ {e : EnvImg} {j nm : Nat} {v : BitVec 64} (h : Answer e j nm v) (hne : entName e j ≠ nm) :
    Answer e (j + 1) nm v := by
  rcases h with ⟨hv, hall⟩ | ⟨i, hi, hn, hgt, hv⟩
  · refine Or.inl ⟨hv, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i j with h | h
    · exact hall i h
    · have : i = j := by omega
      subst this; exact hne
  · refine Or.inr ⟨i, by omega, hn, fun i' h1 h2 => ?_, hv⟩
    rcases Nat.lt_or_ge i' j with h | h
    · exact hgt i' h1 h
    · have : i' = j := by omega
      subst this; exact hne

theorem lp {e : EnvImg} {N : Nat}
    (hpr : ∀ j, j < N → ProbeEnd (mapAt e j) (entName e j) (entSlot e j))
    (hfr : ∀ j, j < N → entName e j ≠ 0) :
    ∀ j, j ≤ N → ∀ nm d, nm ≠ 0 → Visited (mapAt e j) nm d → Stop (mapAt e j) nm d →
      Answer e j nm ((mapAt e j).getD (chain nm d) 0) := by
  intro j
  induction j with
  | zero =>
    intro _ nm d hnm _ hs
    have hz : (mapAt e 0).getD (chain nm d) 0 = 0#64 := by
      simp only [mapAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    exact Or.inl ⟨hz, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hjN nm d hnm hv hs
    unfold Stop at hs
    have hj : j < N := by omega
    have hd : d < SLOTS := stop_lt hv hs
    obtain ⟨dj, hdj, hsj, hvj, hsj'⟩ := hpr j hj
    have hnj0 := hfr j hj
    have hlen : entSlot e j < (mapAt e j).length := by rw [mapAt_length, hsj]; exact chain_lt _ _
    have hset : ∀ k, (mapAt e (j + 1)).getD k 0 =
        if k = entSlot e j then pack (entName e j) (entOff e j) else (mapAt e j).getD k 0 := by
      intro k; simp only [mapAt]; exact getD_set_of_lt _ hlen
    have hvjv : (mapAt e (j + 1)).getD (entSlot e j) 0 = pack (entName e j) (entOff e j) := by
      rw [hset]; simp
    have hold : ∀ k, k ≠ entSlot e j → (mapAt e (j + 1)).getD k 0 = (mapAt e j).getD k 0 := by
      intro k hk; rw [hset]; simp [hk]
    have hlow : fld (pack (entName e j) (entOff e j)) 0 32 = entName e j := pack_low (entName_lt _ _) (entOff_lt _ _)
    have hvne : pack (entName e j) (entOff e j) ≠ 0#64 := pack_ne_zero (entName_lt _ _) (entOff_lt _ _) hnj0
    by_cases hnm' : nm = entName e j
    ·
      subst hnm'
      have hdd : d = dj := by
        rcases Nat.lt_trichotomy d dj with h | h | h
        · exfalso
          have hne : chain (entName e j) d ≠ entSlot e j := by
            rw [hsj]; intro he; exact absurd (chain_inj hd hdj he) (by omega)
          obtain ⟨h1, h2⟩ := hvj d h
          rw [hold _ hne] at hs
          rcases hs with h' | h'
          · exact h1 h'
          · exact h2 h'
        · exact h
        · exfalso
          obtain ⟨-, h2⟩ := hv dj h
          rw [← hsj, hvjv] at h2
          exact h2 hlow
      subst hdd
      rw [← hsj, hvjv]
      exact Or.inr ⟨j, Nat.lt_succ_self j, rfl, fun i' h1 h2 => absurd h2 (by omega), rfl⟩
    ·
      have hne : entName e j ≠ nm := Ne.symm hnm'
      by_cases hk : ∃ k, k ≤ d ∧ chain nm k = entSlot e j
      · obtain ⟨k, hkd, hck⟩ := hk
        have hkd' : k < d := by
          rcases Nat.lt_or_ge k d with h | h
          · exact h
          · exfalso
            have : k = d := by omega
            subst this
            rw [hck, hvjv] at hs
            rcases hs with h' | h'
            · exact hvne h'
            · rw [hlow] at h'; exact hne h'
        have hcd : chain nm d ≠ entSlot e j := by
          rw [← hck]; intro he; exact absurd (chain_inj hd (by omega) he) (by omega)
        have hagree : ∀ i, i ≤ d → i ≠ k → (mapAt e (j + 1)).getD (chain nm i) 0 = (mapAt e j).getD (chain nm i) 0 := by
          intro i hi hik
          apply hold
          rw [← hck]; intro he; exact hik (chain_inj (by omega) (by omega) he)
        have hsj0 : (mapAt e j).getD (entSlot e j) 0 = 0#64 ∨ fld ((mapAt e j).getD (entSlot e j) 0) 0 32 = entName e j := by
          exact hsj'
        rcases hsj0 with h0 | hl
        ·
          have hvk : Visited (mapAt e j) nm k := by
            intro i hi
            have := hv i (by omega)
            rw [hagree i (by omega) (by omega)] at this
            exact this
          have hsk : Stop (mapAt e j) nm k := Or.inl (by rw [hck]; exact h0)
          have ha := ih (by omega) nm k hnm hvk hsk
          rw [hck, h0] at ha
          have hall : ∀ i, i < j → entName e i ≠ nm := by
            rcases ha with ⟨-, hall⟩ | ⟨i, -, hn, -, hv0⟩
            · exact hall
            · exfalso
              have hnm32 : nm < 2 ^ 32 := hn ▸ entName_lt e i
              exact pack_ne_zero hnm32 (entOff_lt e i) hnm hv0.symm
          rw [hagree d (Nat.le_refl d) (by omega)] at hs ⊢
          have hz : (mapAt e j).getD (chain nm d) 0 = 0#64 := by
            rcases hs with h' | h'
            · exact h'
            · exfalso
              rcases mapAt_vals e j (chain nm d) with h'' | ⟨i, hi, h''⟩
              · rw [h'', fld_zero] at h'; exact hnm h'.symm
              · rw [h'', pack_low (entName_lt _ _) (entOff_lt _ _)] at h'; exact hall i hi h'
          rw [hz]
          refine Or.inl ⟨rfl, fun i hi => ?_⟩
          rcases Nat.lt_or_ge i j with h | h
          · exact hall i h
          · have : i = j := by omega
            subst this; exact hne
        ·
          have hvd : Visited (mapAt e j) nm d := by
            intro i hi
            by_cases hik : i = k
            · subst hik
              rw [hck]
              refine ⟨fun h0 => ?_, by rw [hl]; exact hne⟩
              rw [h0, fld_zero] at hl; exact hnj0 hl.symm
            · have := hv i hi
              rw [hagree i (by omega) hik] at this
              exact this
          rw [hagree d (Nat.le_refl d) (by omega)] at hs ⊢
          exact (ih (by omega) nm d hnm hvd hs).succ hne
      ·
        have hagree : ∀ i, i ≤ d → (mapAt e (j + 1)).getD (chain nm i) 0 = (mapAt e j).getD (chain nm i) 0 := by
          intro i hi
          apply hold
          intro he; exact hk ⟨i, hi, he⟩
        have hvd : Visited (mapAt e j) nm d := by
          intro i hi
          have := hv i hi
          rw [hagree i (by omega)] at this
          exact this
        rw [hagree d (Nat.le_refl d)] at hs ⊢
        exact (ih (by omega) nm d hnm hvd hs).succ hne

/-! ## `List.find?` on a list read oldest first -/

theorem find?_none_of_rev {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ (i : Nat) (c : α), l.reverse[i]? = some c → p c = false) : l.find? p = none := by
  rw [List.find?_eq_none]
  intro c hc
  have hc' : c ∈ l.reverse := List.mem_reverse.mpr hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc'
  have := h i c (by rw [List.getElem?_eq_getElem hi, hci])
  simp [this]

theorem find?_some_of_rev {α : Type} : ∀ (l : List α) (p : α → Bool) (i : Nat) (c : α),
    l.reverse[i]? = some c → p c = true →
    (∀ i' (c' : α), i < i' → l.reverse[i']? = some c' → p c' = false) → l.find? p = some c
  | [], _, i, c, hc, _, _ => by simp at hc
  | a :: t, p, i, c, hc, hp, hgt => by
    have hrev : (a :: t).reverse = t.reverse ++ [a] := List.reverse_cons
    have hlt : i < t.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      simpa using this
    by_cases hit : i = t.length
    · subst hit
      have hca : c = a := by
        rw [hrev, List.getElem?_append_right (by simp)] at hc
        simpa using hc.symm
      subst hca
      simp [hp]
    · have hit' : i < t.length := by omega
      have hpa : p a = false := hgt t.length a (by omega)
        (by rw [hrev, List.getElem?_append_right (by simp)]; simp)
      rw [List.find?_cons, hpa]
      refine find?_some_of_rev t p i c ?_ hp ?_
      · rw [hrev, List.getElem?_append_left (by simpa using hit')] at hc; exact hc
      · intro i' c' hii' hc'
        have hi'lt : i' < t.length := (List.getElem?_eq_some_iff.mp hc').1 |> fun h => by simpa using h
        exact hgt i' c' hii' (by rw [hrev, List.getElem?_append_left (by simpa using hi'lt)]; exact hc')

/-! ## Bounds at `Nat` (a `Handle`-typed `<` is invisible to `omega`) -/

/-! ## Machine words in the forms the stepper leaves (BitVec arithmetic only) -/

theorem idx0 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) : (r * 8#64).toNat / 8 = n := by
  rw [BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; omega

theorem sw32_toNat (w : BitVec 64) : (BitVec.setWidth 32 w).toNat = fld w 0 32 := by
  rw [BitVec.toNat_setWidth]; simp [fld]

/-- The probe's first slot: `movl %edi, %ecx; andl $MASK, %ecx`. -/
theorem slot0_toNat (r : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r &&& 2097151#32)).toNat = chain r.toNat 0 := by
  rw [chain_zero, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  have h : (2097151#32).toNat = 2 ^ 21 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  simp only [SLOTS]
  have := r.isLt
  omega

/-- The probe's next slot: `addl $1, %ecx; andl $MASK, %ecx`. -/
theorem slot_succ_toNat {r : BitVec 64} {nm d : Nat} (hr : r.toNat = chain nm d) :
    (BitVec.setWidth 64 ((BitVec.setWidth 32 r + 1#32) &&& 2097151#32)).toNat = chain nm (d + 1) := by
  rw [← chain_succ, ← hr, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth]
  have h : (2097151#32).toNat = 2 ^ 21 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  have hl : r.toNat < SLOTS := hr ▸ chain_lt nm d
  simp only [SLOTS] at hl ⊢
  simp only [BitVec.toNat_ofNat]
  omega

/-- The compare of the low halves (`cmpl %edi, %r8d`) at a name below `2^32`. -/
theorem low_eq_iff {w r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 32 w = BitVec.setWidth 32 r ↔ fld w 0 32 = n := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [sw32_toNat, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [sw32_toNat, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, h]

/-- The hit's address: `shrq $32, %r8` of the slot `pack n o`, scaled by 8. -/
theorem pack_shr_mul8 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (pack x y >>> 32) * 8#64 = BitVec.ofNat 64 (8 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, pack_toNat hx hy]
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ofNat_eq_zero {N : Nat} (h : BitVec.ofNat 64 N = 0#64) (hN : N < 2 ^ 64) : N = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN] at this
  exact this

theorem fuel_dec {f : Nat} (h1 : 1 ≤ f) (hf : f < 2 ^ 64) : BitVec.ofNat 64 f - 1#64 = BitVec.ofNat 64 (f - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## The three paths -/

section Paths

variable {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {n : Handle} {v : NodeN}

end Paths

end ConLecheX86.Prove.Env
