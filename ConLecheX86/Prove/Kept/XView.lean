import ConLecheX86.Prove.Kept.PutOK
import ConLecheX86.Prove.Kept.XGetL

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Kept

/-- **The view invariant of the X-map**: no duplicate key, every occupied slot on its key's probe chain, no
two occupied slots sharing a record. -/
structure XInv (t : XImg) : Prop where
  nodup : ∀ i j, i < t.n → j < t.n → t.slot i ≠ 0#64 → t.slot j ≠ 0#64 → lo32 (t.slot i) = lo32 (t.slot j) → i = j
  path : ∀ i, i < t.n → t.slot i ≠ 0#64 → ∃ d, d < t.len ∧ t.place (lo32 (t.slot i)) d = i ∧
    ∀ d', d' < d → t.slot (t.place (lo32 (t.slot i)) d') ≠ 0#64
  rdist : ∀ i j, i < t.n → j < t.n → t.slot i ≠ 0#64 → t.slot j ≠ 0#64 → hi32 (t.slot i) = hi32 (t.slot j) → i = j

namespace XImg

open ConLecheX86.Prove.Kept.XGet

/-! ## Words, walks -/

/-! ## The images after a put: what depends on what -/

theorem slot_congr {t t' : XImg} (hs : t'.slots = t.slots) (i : Nat) : t'.slot i = t.slot i := by
  unfold slot; rw [hs]

theorem n_congr {t t' : XImg} (hl : t'.lg = t.lg) : t'.n = t.n := by
  unfold n; rw [hl]

theorem place_congr {t t' : XImg} (hl : t'.lg = t.lg) (hh : t'.ord = t.ord) (x d : Nat) : t'.place x d = t.place x d := by
  unfold place; rw [hl, hh]

theorem len_congr {t t' : XImg} (hl : t'.lg = t.lg) : t'.len = t.len := by
  unfold len; rw [n_congr hl]

theorem findAux_congr {t t' : XImg} (hs : t'.slots = t.slots) (hl : t'.lg = t.lg) (hh : t'.ord = t.ord) (h : Nat) :
    ∀ f d, t'.findAux h f d = t.findAux h f d
  | 0, _ => rfl
  | f + 1, d => by
    simp only [findAux, slot_congr hs, place_congr hl hh, findAux_congr hs hl hh h f (d + 1)]

theorem find_congr {t t' : XImg} (hs : t'.slots = t.slots) (hl : t'.lg = t.lg) (hh : t'.ord = t.ord) (h : Nat) :
    t'.find h = t.find h := by
  unfold find; rw [findAux_congr hs hl hh, len_congr hl]

/-! ## The probe (`findAux`) -/

theorem findAux_spec (t : XImg) {h i : Nat} :
    ∀ f d, t.findAux h f d = some i → i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h
  | 0, d, hf => by simp [findAux] at hf
  | f + 1, d, hf => by
    by_cases hz : t.slot (t.place h d) = 0#64
    · rw [XL.findAux_miss t hz] at hf; cases hf
    · by_cases hl : lo32 (t.slot (t.place h d)) = h
      · rw [XL.findAux_hit t hz hl] at hf; cases hf; exact ⟨t.place_lt _ _, hz, hl⟩
      · rw [XL.findAux_next t hz hl] at hf; exact findAux_spec t f (d + 1) hf

/-- **A hit of the probe is an occupied slot that holds the key.** -/
theorem find_spec {t : XImg} {h i : Nat} (hf : t.find h = some i) :
    i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h :=
  findAux_spec t _ _ hf

/-- A probe that meets only occupied slots of other keys before distance `ds`, where the key is, hits there. -/
theorem findAux_reach (t : XImg) {h ds : Nat} (hz : t.slot (t.place h ds) ≠ 0#64)
    (hl : lo32 (t.slot (t.place h ds)) = h)
    (hpre : ∀ d', d' < ds → t.slot (t.place h d') ≠ 0#64 ∧ lo32 (t.slot (t.place h d')) ≠ h) :
    ∀ m f d, d + m = ds → t.findAux h (f + m + 1) d = some (t.place h ds)
  | 0, f, d, hd => by
    rw [show d = ds by lia]
    exact XL.findAux_hit t hz hl
  | m + 1, f, d, hd => by
    obtain ⟨h1, h2⟩ := hpre d (by lia)
    rw [show f + (m + 1) + 1 = (f + m + 1) + 1 by lia, XL.findAux_next t h1 h2]
    exact findAux_reach t hz hl hpre m f (d + 1) (by lia)

/-! ## Where the probe stops (`stopAux`) -/

theorem stopAux_empty (t : XImg) {h f d : Nat} (hz : t.slot (t.place h d) = 0#64) :
    t.stopAux h (f + 1) d = t.place h d := by
  simp only [stopAux, hz, ↓reduceIte]

theorem stopAux_hit (t : XImg) {h f d : Nat} (hz : t.slot (t.place h d) ≠ 0#64)
    (hl : lo32 (t.slot (t.place h d)) = h) :
    t.stopAux h (f + 1) d = t.place h d := by
  simp only [stopAux, hz, hl, ↓reduceIte]

theorem stopAux_next (t : XImg) {h f d : Nat} (hz : t.slot (t.place h d) ≠ 0#64)
    (hl : lo32 (t.slot (t.place h d)) ≠ h) :
    t.stopAux h (f + 1) d = t.stopAux h f (d + 1) := by
  simp only [stopAux, hz, hl, ↓reduceIte]

/-- The stop of the probe from distance `d` with `f` steps: some distance `d''` in `[d, d + f]`, every slot
before it occupied by another key, and (when the steps did not run out) an empty slot or the key's slot. -/
theorem stopAux_path (t : XImg) (h : Nat) : ∀ f d, ∃ d'', d ≤ d'' ∧ d'' ≤ d + f ∧
    t.stopAux h f d = t.place h d'' ∧
    (d'' < d + f → t.slot (t.place h d'') = 0#64 ∨ lo32 (t.slot (t.place h d'')) = h) ∧
    ∀ d', d ≤ d' → d' < d'' → t.slot (t.place h d') ≠ 0#64 ∧ lo32 (t.slot (t.place h d')) ≠ h
  | 0, d => ⟨d, Nat.le_refl _, by lia, rfl, fun hlt => absurd hlt (by lia),
      fun _ h1 h2 => absurd h2 (by lia)⟩
  | f + 1, d => by
    by_cases hz : t.slot (t.place h d) = 0#64
    · exact ⟨d, Nat.le_refl _, by lia, stopAux_empty t hz, fun _ => Or.inl hz,
        fun _ h1 h2 => absurd h2 (by lia)⟩
    · by_cases hl : lo32 (t.slot (t.place h d)) = h
      · exact ⟨d, Nat.le_refl _, by lia, stopAux_hit t hz hl, fun _ => Or.inr hl,
          fun _ h1 h2 => absurd h2 (by lia)⟩
      · obtain ⟨d'', h1, h2, h3, h4, h5⟩ := stopAux_path t h f (d + 1)
        refine ⟨d'', by lia, by lia, ?_, fun hlt => h4 (by lia), ?_⟩
        · rw [stopAux_next t hz hl]; exact h3
        · intro d' h6 h7
          by_cases hd : d' = d
          · rw [hd]; exact ⟨hz, hl⟩
          · exact h5 d' (by lia) h7

/-- **The probe's stop in a table with an empty slot**: within `len` steps, at an empty slot or the key's slot,
through occupied slots of other keys. -/
theorem stop_path {t : XImg} (hf : ∃ i, i < t.n ∧ t.slot i = 0#64) (h : Nat) : ∃ ds, ds < t.len ∧ t.stop h = t.place h ds ∧
    (t.slot (t.stop h) = 0#64 ∨ lo32 (t.slot (t.stop h)) = h) ∧
    ∀ d', d' < ds → t.slot (t.place h d') ≠ 0#64 ∧ lo32 (t.slot (t.place h d')) ≠ h := by
  obtain ⟨ds, -, h2, h3, h4, h5⟩ := stopAux_path t h t.len 0
  obtain ⟨de, hde, hze⟩ := XL.exists_empty hf h
  have hds : ds ≤ de := by
    apply Nat.le_of_not_lt; intro hlt
    exact (h5 de (Nat.zero_le _) hlt).1 hze
  have hst : t.stop h = t.place h ds := h3
  refine ⟨ds, by lia, hst, ?_, fun d' hd' => h5 d' (Nat.zero_le _) hd'⟩
  rw [hst]; exact h4 (by lia)

theorem findAux_stopAux (t : XImg) {h i : Nat} : ∀ f d, t.findAux h f d = some i → t.stopAux h f d = i
  | 0, d, hf => by simp [findAux] at hf
  | f + 1, d, hf => by
    by_cases hz : t.slot (t.place h d) = 0#64
    · rw [XL.findAux_miss t hz] at hf; cases hf
    · by_cases hl : lo32 (t.slot (t.place h d)) = h
      · rw [XL.findAux_hit t hz hl] at hf; cases hf; exact stopAux_hit t hz hl
      · rw [XL.findAux_next t hz hl] at hf; rw [stopAux_next t hz hl]; exact findAux_stopAux t f (d + 1) hf

theorem stop_of_find {t : XImg} {h i : Nat} (hf : t.find h = some i) : t.stop h = i :=
  findAux_stopAux t _ _ hf

/-- An empty stop slot: the probe misses. -/
theorem find_none_of_stop {t : XImg} {h : Nat} (hz : t.slot (t.stop h) = 0#64) : t.find h = none := by
  cases hf : t.find h with
  | none => rfl
  | some i =>
    have h1 := stop_of_find hf
    have h2 := (find_spec hf).2.1
    rw [h1] at hz; exact absurd hz h2

/-! ## `putK`'s three cases -/

theorem putK_eq_full (t : XImg) {k h v : Nat} (hz : t.slot (t.stop h) = 0#64)
    (hc : ¬ (t.count < t.limit ∧ t.top < t.rlim)) : t.putK k h v = t := by
  simp only [putK, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc]

theorem putK_eq_hit (t : XImg) {k h v : Nat} (hnz : t.slot (t.stop h) ≠ 0#64) :
    t.putK k h v = { t with recs := setRec t.recs (hi32 (t.slot (t.stop h))) k v } := by
  simp only [putK, ne_eq, hnz, not_false_eq_true, ↓reduceIte]

theorem putK_eq_new (t : XImg) {k h v : Nat} (hz : t.slot (t.stop h) = 0#64)
    (hc : t.count < t.limit ∧ t.top < t.rlim) :
    t.putK k h v = { t with
      slots := t.slots.set (t.stop h) (BitVec.ofNat 64 (h + 2 ^ 32 * t.top))
      count := t.count + 1
      top := t.top + 1
      recs := setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
        (4 * t.top + 3) 0#64) t.top k v } := by
  simp only [putK, hz, ne_eq, not_true_eq_false, ↓reduceIte, hc.1, hc.2, and_self]

/-! ## Record words -/

theorem fld_zero64 (lo k : Nat) : fld (0#64).toNat lo k = 0 := by
  simp [fld]

/-- The four words of a new record are zeroed (a record is four words, R0 XR_SHIFT 5). -/
theorem getD_set4 (l : List (BitVec 64)) (a j : Nat) :
    ((((l.set a 0#64).set (a + 1) 0#64).set (a + 2) 0#64).set (a + 3) 0#64).getD j 0#64 =
      if a ≤ j ∧ j < a + 4 then 0#64 else l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h3 : a + 3 = j
  · rw [ite_eq_left h3, ite_eq_left (show a ≤ j ∧ j < a + 4 by lia)]; split <;> rfl
  · rw [ite_eq_right h3]
    by_cases h2 : a + 2 = j
    · rw [ite_eq_left h2, ite_eq_left (show a ≤ j ∧ j < a + 4 by lia)]; split <;> rfl
    · rw [ite_eq_right h2]
      by_cases h1 : a + 1 = j
      · rw [ite_eq_left h1, ite_eq_left (show a ≤ j ∧ j < a + 4 by lia)]; split <;> rfl
      · rw [ite_eq_right h1]
        by_cases h0 : a = j
        · rw [ite_eq_left h0, ite_eq_left (show a ≤ j ∧ j < a + 4 by lia)]; split <;> rfl
        · rw [ite_eq_right h0, ite_eq_right (show ¬ (a ≤ j ∧ j < a + 4) by lia)]

/-- **A record slot after `setRec`**: the stored value at the slot written, the old field elsewhere. -/
theorem fld_setRec (recs : List (BitVec 64)) {x k : Nat} (v : Nat) (x' k' : Nat) (hk : k < 8) (hk' : k' < 8)
    (hlen : 4 * x + 3 < recs.length) :
    fld ((setRec recs x k v).getD (4 * x' + k' / 2) 0#64).toNat (32 * (k' % 2)) 32 =
      if x' = x ∧ k' = k then v % 2 ^ 32 else fld (recs.getD (4 * x' + k' / 2) 0#64).toNat (32 * (k' % 2)) 32 := by
  unfold setRec
  have hidx : 4 * x + k / 2 < recs.length := by lia
  have hb : 4 * (k % 2) + Width.bytes .W32 ≤ 8 := by
    show 4 * (k % 2) + 4 ≤ 8; lia
  by_cases hw : 4 * x' + k' / 2 = 4 * x + k / 2
  · rw [hw, List.getD_eq_getElem?_getD, List.getElem?_set_self hidx, Option.getD_some]
    by_cases hkk : k' = k
    · rw [hkk, ite_eq_left (show x' = x ∧ k = k from ⟨by lia, rfl⟩)]
      have := fld_putW_in' (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
        (lo := 32 * (k % 2)) (k := 32) hb (by lia) (by show _ ≤ _ + 32; lia)
      rw [this, show 32 * (k % 2) - 8 * (4 * (k % 2)) = 0 by lia, fld_zero_lo, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · rw [ite_eq_right (show ¬ (x' = x ∧ k' = k) from fun hc => hkk hc.2)]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · have h1 : k' % 2 = 1 := by lia
        have := fld_putW_above (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
          (lo := 32 * (k' % 2)) (k := 32) hb (by show 8 * (4 * (k % 2) + 4) ≤ 32 * (k' % 2); lia)
        exact this
      · have h1 : k' % 2 = 0 := by lia
        have := fld_putW_below (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
          (lo := 32 * (k' % 2)) (k := 32) hb (by lia)
        exact this
  · rw [X86WP.Heap.getD_set_ne _ _ _ (fun he => hw he.symm)]
    rw [ite_eq_right (show ¬ (x' = x ∧ k' = k) by rintro ⟨rfl, rfl⟩; exact hw rfl)]

/-- `recAt` of an image whose records are `setRec` of another's. -/
theorem recAt_setRec {t t' : XImg} {x k v : Nat} (hr : t'.recs = setRec t.recs x k v) (hk : k < 8)
    (hlen : 4 * x + 3 < t.recs.length) (x' k' : Nat) (hk' : k' < 8) :
    t'.recAt x' k' = if x' = x ∧ k' = k then v % 2 ^ 32 else t.recAt x' k' := by
  unfold recAt; rw [hr]; exact fld_setRec t.recs v x' k' hk hk' hlen

/-- `recAt` of the image after a new record `top` (its four words zeroed, then slot `k` set), at a record
`x' ≤ top`. -/
theorem recAt_new {t T : XImg} {k v : Nat}
    (hr : T.recs = setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
      (4 * t.top + 3) 0#64) t.top k v) (hk : k < 8)
    (hlen : 4 * t.top + 3 < t.recs.length) (x' k' : Nat) (hk' : k' < 8) (hx' : x' ≤ t.top) :
    T.recAt x' k' = if x' = t.top ∧ k' = k then v % 2 ^ 32 else if x' = t.top then 0 else t.recAt x' k' := by
  have hlen' : 4 * t.top + 3 < ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
      (4 * t.top + 3) 0#64).length := by
    simpa using hlen
  unfold recAt
  rw [hr, fld_setRec _ v x' k' hk hk' hlen', getD_set4]
  by_cases h1 : x' = t.top
  · have hc4 : 4 * t.top ≤ 4 * x' + k' / 2 ∧ 4 * x' + k' / 2 < 4 * t.top + 4 := by lia
    rw [ite_eq_left hc4, fld_zero64, ite_eq_left h1]
  · have hc4 : ¬ (4 * t.top ≤ 4 * x' + k' / 2 ∧ 4 * x' + k' / 2 < 4 * t.top + 4) := by lia
    rw [ite_eq_right hc4, ite_eq_right (show ¬ (x' = t.top ∧ k' = k) from fun hc => h1 hc.1),
      ite_eq_right (show ¬ (x' = t.top ∧ k' = k) from fun hc => h1 hc.1), ite_eq_right h1]

end XImg

/-! ## The invariant: the probe finds every key that is there -/

/-- **The probe of the key of an occupied slot finds that slot.** -/
theorem XInv.find_some {t : XImg} (hinv : XInv t) {i : Nat} (hi : i < t.n) (hs : t.slot i ≠ 0#64) :
    t.find (lo32 (t.slot i)) = some i := by
  obtain ⟨d, hd, hw, hpre⟩ := hinv.path i hi hs
  obtain ⟨d0, h0, hw0, hmin⟩ : ∃ d0, d0 ≤ d ∧ t.place (lo32 (t.slot i)) d0 = i ∧ ∀ e, e < d0 → t.place (lo32 (t.slot i)) e ≠ i := by
    clear hpre
    induction d with
    | zero => exact ⟨0, Nat.le_refl _, hw, fun e he => absurd he (Nat.not_lt_zero e)⟩
    | succ d ih =>
      by_cases h1 : ∃ e, e ≤ d ∧ t.place (lo32 (t.slot i)) e = i
      · obtain ⟨e, he, hwe⟩ := h1
        have key : ∀ m e, e ≤ m → t.place (lo32 (t.slot i)) e = i → ∃ d0, d0 ≤ m ∧ t.place (lo32 (t.slot i)) d0 = i ∧
            ∀ e', e' < d0 → t.place (lo32 (t.slot i)) e' ≠ i := by
          intro m
          induction m with
          | zero => intro e he hwe; exact ⟨0, Nat.le_refl _, by rwa [Nat.le_zero.mp he] at hwe, fun e' he' => absurd he' (Nat.not_lt_zero e')⟩
          | succ m ihm =>
            intro e he hwe
            by_cases h2 : ∃ e2, e2 ≤ m ∧ t.place (lo32 (t.slot i)) e2 = i
            · obtain ⟨e2, he2, hwe2⟩ := h2
              obtain ⟨d0, h3, h4, h5⟩ := ihm e2 he2 hwe2
              exact ⟨d0, by lia, h4, h5⟩
            · refine ⟨e, he, hwe, fun e' he' hc => h2 ⟨e', by lia, hc⟩⟩
        obtain ⟨d0, h3, h4, h5⟩ := key d e he hwe
        exact ⟨d0, by lia, h4, h5⟩
      · exact ⟨d + 1, Nat.le_refl _, hw, fun e he hc => h1 ⟨e, by lia, hc⟩⟩
  have hz : t.slot (t.place (lo32 (t.slot i)) d0) ≠ 0#64 := by rw [hw0]; exact hs
  have hl : lo32 (t.slot (t.place (lo32 (t.slot i)) d0)) = lo32 (t.slot i) := by rw [hw0]
  have hpre' : ∀ d', d' < d0 → t.slot (t.place (lo32 (t.slot i)) d') ≠ 0#64 ∧
      lo32 (t.slot (t.place (lo32 (t.slot i)) d')) ≠ lo32 (t.slot i) := fun d' hd' =>
    ⟨hpre d' (by lia), fun hl' => hmin d' hd' (hinv.nodup _ _ (t.place_lt _ _) hi (hpre d' (by lia)) hs hl')⟩
  unfold XImg.find
  have := XImg.findAux_reach t hz hl hpre' d0 (t.len - d0 - 1) 0 (by lia)
  rw [show t.len - d0 - 1 + d0 + 1 = t.len by lia] at this
  rw [this, hw0]

theorem XInv.find_iff {t : XImg} (hinv : XInv t) {h i : Nat} :
    t.find h = some i ↔ i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h := by
  constructor
  · exact XImg.find_spec
  · rintro ⟨hi, hs, hl⟩
    rw [← hl]; exact hinv.find_some hi hs

theorem XInv.find_none {t : XImg} (hinv : XInv t) {h : Nat}
    (hno : ∀ i, i < t.n → t.slot i ≠ 0#64 → lo32 (t.slot i) ≠ h) : t.find h = none := by
  cases hf : t.find h with
  | none => rfl
  | some i =>
    have := hinv.find_iff.mp hf
    exact absurd this.2.2 (hno i this.1 this.2.1)

/-- A non-empty stop slot: the probe hits there. -/
theorem XInv.find_of_stop {t : XImg} (hok : XOK t) (hinv : XInv t) {h : Nat} (hz : t.slot (t.stop h) ≠ 0#64) :
    t.find h = some (t.stop h) := by
  obtain ⟨_, _, _, hor, -⟩ := XImg.stop_path (XGet.XL.free hok) h
  have hl : lo32 (t.slot (t.stop h)) = h := hor.resolve_left hz
  have := hinv.find_some (XImg.stop_lt t h) hz
  rw [hl] at this; exact this

/-! ## The invariant is kept by `kr_x_put` -/

/-- Filling the empty stop slot of `h` with a word of key `h` and a fresh record index keeps `XInv`. -/
theorem XInv.of_fill {t t' : XImg} (hok : XOK t) (hinv : XInv t) {h : Nat} {w : BitVec 64}
    (hlg : t'.lg = t.lg) (hsh : t'.ord = t.ord) (hsl : ∀ i, t'.slot i = if i = t.stop h then w else t.slot i)
    (hz : t.slot (t.stop h) = 0#64) (hw0 : w ≠ 0#64) (hwl : lo32 w = h) (hwh : hi32 w = t.top) : XInv t' := by
  have hn : t'.n = t.n := XImg.n_congr hlg
  have hln : t'.len = t.len := XImg.len_congr hlg
  have hplace : ∀ x d, t'.place x d = t.place x d := XImg.place_congr hlg hsh
  obtain ⟨ds, hds, hsw, -, hpre⟩ := XImg.stop_path (XGet.XL.free hok) h
  have hnoh : ∀ i, i < t.n → t.slot i ≠ 0#64 → lo32 (t.slot i) ≠ h := by
    intro i hi hs hl
    obtain ⟨d, hd, hw, hp⟩ := hinv.path i hi hs
    rw [hl] at hw hp
    rcases Nat.lt_trichotomy d ds with hlt | heq | hgt
    · exact (hpre d hlt).2 (by rw [hw]; exact hl)
    · rw [heq] at hw; rw [hsw, hw] at hz; exact hs hz
    · exact hp ds hgt (by rw [← hsw]; exact hz)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hsi hsj hl
    rw [hn] at hi hj
    simp only [hsl] at hsi hsj hl
    by_cases hi0 : i = t.stop h <;> by_cases hj0 : j = t.stop h
    · exact hi0.trans hj0.symm
    · rw [ite_eq_left hi0] at hl; rw [ite_eq_right hj0] at hsj hl
      exact absurd (hwl.symm.trans hl).symm (hnoh j hj hsj)
    · rw [ite_eq_right hi0] at hsi hl; rw [ite_eq_left hj0] at hl
      exact absurd (hl.trans hwl) (hnoh i hi hsi)
    · rw [ite_eq_right hi0] at hsi hl; rw [ite_eq_right hj0] at hsj hl
      exact hinv.nodup i j hi hj hsi hsj hl
  · intro i hi hsi
    rw [hn] at hi
    by_cases hi0 : i = t.stop h
    · have hsi' : t'.slot i = w := by rw [hsl, ite_eq_left hi0]
      rw [hsi', hwl]
      refine ⟨ds, by rw [hln]; exact hds, by rw [hplace, hi0, hsw], ?_⟩
      intro d' hd'
      rw [hplace, hsl]
      have hne : t.place h d' ≠ t.stop h := fun he => (hpre d' hd').1 (by rw [he]; exact hz)
      rw [ite_eq_right hne]; exact (hpre d' hd').1
    · have hsi' : t'.slot i = t.slot i := by rw [hsl, ite_eq_right hi0]
      rw [hsi'] at hsi ⊢
      obtain ⟨d, hd, hw, hp⟩ := hinv.path i hi hsi
      refine ⟨d, by rw [hln]; exact hd, by rw [hplace]; exact hw, ?_⟩
      intro d' hd'
      rw [hplace, hsl]
      split
      · exact hw0
      · exact hp d' hd'
  · intro i j hi hj hsi hsj hr
    rw [hn] at hi hj
    simp only [hsl] at hsi hsj hr
    by_cases hi0 : i = t.stop h <;> by_cases hj0 : j = t.stop h
    · exact hi0.trans hj0.symm
    · rw [ite_eq_left hi0] at hr; rw [ite_eq_right hj0] at hsj hr
      have := hok.idx j hj hsj; lia
    · rw [ite_eq_right hi0] at hsi hr; rw [ite_eq_left hj0] at hr
      have := hok.idx i hi hsi; lia
    · rw [ite_eq_right hi0] at hsi hr; rw [ite_eq_right hj0] at hsj hr
      exact hinv.rdist i j hi hj hsi hsj hr

/-- **`kr_x_put` keeps `XInv`.** -/
theorem XInv.putK {t : XImg} (hok : XOK t) (hinv : XInv t) (k h v : Nat) (hh : h < 2 ^ 32) :
    XInv (t.putK k h v) := by
  by_cases hz : t.slot (t.stop h) = 0#64
  · by_cases hc : t.count < t.limit ∧ t.top < t.rlim
    · have hrc := hok.rlim_le
      simp only [cXrec] at hrc
      have htop : t.top < 2 ^ 32 := by have := hc.2; lia
      have hjl : t.stop h < t.slots.length := by rw [hok.len]; exact XImg.stop_lt t h
      rw [XImg.putK_eq_new t hz hc]
      exact XInv.of_fill hok hinv rfl rfl (fun i => XImg.slot_set t _ _ i hjl) hz
        (XImg.new_ne h t.top hh hok.top_pos (by have := hc.2; lia))
        (XImg.lo32_new h t.top hh htop) (XImg.hi32_new h t.top hh htop)
    · rw [XImg.putK_eq_full t hz hc]; exact hinv
  · rw [XImg.putK_eq_hit t hz]; exact ⟨hinv.nodup, hinv.path, hinv.rdist⟩

/-! ## `kr_x_get` after `kr_x_put` -/

/-! ## The empty X-map -/

/-- **The image of an empty X-map has `XInv`** (no occupied slot). -/
theorem XInv.empty (lg : Nat) (mbase rbase : BitVec 64) (limit : Nat) (recs : List (BitVec 64)) {rlim : Nat} {mk b2 : BitVec 64}
    {m2 : ConLecheX86.Model.FormSets.Sets} {off : Bool} : XInv ⟨mbase, lg, 0, limit, List.replicate (2 ^ lg) 0#64, rbase, 1, recs, rlim, true, mk, b2, m2, off⟩ := by
  have hz : ∀ i, XImg.slot ⟨mbase, lg, 0, limit, List.replicate (2 ^ lg) 0#64, rbase, 1, recs, rlim, true, mk, b2, m2, off⟩ i = 0#64 := by
    intro i
    simp only [XImg.slot, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  exact ⟨fun i _ _ _ hs _ _ => absurd (hz i) hs, fun i _ hs => absurd (hz i) hs,
    fun i _ _ _ hs _ _ => absurd (hz i) hs⟩

end ConLecheX86.Prove.Kept
