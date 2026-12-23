import ConLecheX86.Prove.Kept.PutOK
import ConLecheX86.Prove.Kept.XGet

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Kept

/-- **The view invariant of the X-map**: no duplicate key, every occupied slot on its key's probe chain, no
two occupied slots sharing a record. -/
structure XInv (t : XImg) : Prop where
  nodup : ∀ i j, i < t.n → j < t.n → t.slot i ≠ 0#64 → t.slot j ≠ 0#64 → lo32 (t.slot i) = lo32 (t.slot j) → i = j
  path : ∀ i, i < t.n → t.slot i ≠ 0#64 → ∃ d, d < t.n ∧ t.walk (t.home (lo32 (t.slot i))) d = i ∧
    ∀ d', d' < d → t.slot (t.walk (t.home (lo32 (t.slot i))) d') ≠ 0#64
  rdist : ∀ i j, i < t.n → j < t.n → t.slot i ≠ 0#64 → t.slot j ≠ 0#64 → hi32 (t.slot i) = hi32 (t.slot j) → i = j

namespace XImg

open ConLecheX86.Prove.Kept.XGet

/-! ## Words, walks -/

theorem lo32_new (h top : Nat) (hh : h < 2 ^ 32) (ht : top < 2 ^ 32) :
    lo32 (BitVec.ofNat 64 (h + 2 ^ 32 * top)) = h := by
  simp only [lo32, X86WP.Heap.fld, BitVec.toNat_ofNat]
  have : h + 2 ^ 32 * top < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

/-- The walk from one slot visits `n` different slots in its first `n` steps. -/
theorem walk_inj (t : XImg) {y d d' : Nat} (hd : d < t.n) (hd' : d' < t.n) (he : t.walk y d = t.walk y d') :
    d = d' := by
  unfold walk at he
  have hn : 0 < t.n := Nat.two_pow_pos _
  rw [Nat.add_mod y d, Nat.mod_eq_of_lt hd, Nat.add_mod y d', Nat.mod_eq_of_lt hd'] at he
  have hr := Nat.mod_lt y hn
  generalize y % t.n = r at he hr
  generalize t.n = n at hd hd' hr he
  by_cases h1 : r + d < n <;> by_cases h2 : r + d' < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at he; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he; omega
  · rw [Nat.mod_eq_sub_mod (a := r + d) (by omega), Nat.mod_eq_of_lt (a := r + d - n) (by omega),
      Nat.mod_eq_sub_mod (a := r + d') (by omega), Nat.mod_eq_of_lt (a := r + d' - n) (by omega)] at he
    omega

/-! ## The images after a put: what depends on what -/

theorem slot_congr {t t' : XImg} (hs : t'.slots = t.slots) (i : Nat) : t'.slot i = t.slot i := by
  unfold slot; rw [hs]

theorem n_congr {t t' : XImg} (hl : t'.lg = t.lg) : t'.n = t.n := by
  unfold n; rw [hl]

theorem home_congr {t t' : XImg} (hl : t'.lg = t.lg) (x : Nat) : t'.home x = t.home x := by
  unfold home; rw [hl]

theorem walk_congr {t t' : XImg} (hl : t'.lg = t.lg) (x d : Nat) : t'.walk x d = t.walk x d := by
  unfold walk; rw [n_congr hl]

theorem findAux_congr {t t' : XImg} (hs : t'.slots = t.slots) (hl : t'.lg = t.lg) (h : Nat) :
    ∀ f d, t'.findAux h f d = t.findAux h f d
  | 0, _ => rfl
  | f + 1, d => by
    simp only [findAux, slot_congr hs, home_congr hl, walk_congr hl, findAux_congr hs hl h f (d + 1)]

theorem find_congr {t t' : XImg} (hs : t'.slots = t.slots) (hl : t'.lg = t.lg) (h : Nat) :
    t'.find h = t.find h := by
  unfold find; rw [findAux_congr hs hl, n_congr hl]

/-! ## The probe (`findAux`) -/

theorem findAux_spec (t : XImg) {h i : Nat} :
    ∀ f d, t.findAux h f d = some i → i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h
  | 0, d, hf => by simp [findAux] at hf
  | f + 1, d, hf => by
    by_cases hz : t.slot (t.walk (t.home h) d) = 0#64
    · rw [XL.findAux_miss t hz] at hf; cases hf
    · by_cases hl : lo32 (t.slot (t.walk (t.home h) d)) = h
      · rw [XL.findAux_hit t hz hl] at hf; cases hf; exact ⟨XL.walk_lt t _ _, hz, hl⟩
      · rw [XL.findAux_next t hz hl] at hf; exact findAux_spec t f (d + 1) hf

/-- **A hit of the probe is an occupied slot that holds the key.** -/
theorem find_spec {t : XImg} {h i : Nat} (hf : t.find h = some i) :
    i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h :=
  findAux_spec t _ _ hf

/-- A probe that meets only occupied slots of other keys before distance `ds`, where the key is, hits there. -/
theorem findAux_reach (t : XImg) {h ds : Nat} (hz : t.slot (t.walk (t.home h) ds) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) ds)) = h)
    (hpre : ∀ d', d' < ds → t.slot (t.walk (t.home h) d') ≠ 0#64 ∧ lo32 (t.slot (t.walk (t.home h) d')) ≠ h) :
    ∀ m f d, d + m = ds → t.findAux h (f + m + 1) d = some (t.walk (t.home h) ds)
  | 0, f, d, hd => by
    rw [show d = ds by omega]
    exact XL.findAux_hit t hz hl
  | m + 1, f, d, hd => by
    obtain ⟨h1, h2⟩ := hpre d (by omega)
    rw [show f + (m + 1) + 1 = (f + m + 1) + 1 by omega, XL.findAux_next t h1 h2]
    exact findAux_reach t hz hl hpre m f (d + 1) (by omega)

/-! ## Where the probe stops (`stopAux`) -/

theorem stopAux_empty (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) = 0#64) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [stopAux, hz, ↓reduceIte]

theorem stopAux_hit (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) = h) :
    t.stopAux h (f + 1) d = t.walk (t.home h) d := by
  simp only [stopAux, hz, hl, ↓reduceIte]

theorem stopAux_next (t : XImg) {h f d : Nat} (hz : t.slot (t.walk (t.home h) d) ≠ 0#64)
    (hl : lo32 (t.slot (t.walk (t.home h) d)) ≠ h) :
    t.stopAux h (f + 1) d = t.stopAux h f (d + 1) := by
  simp only [stopAux, hz, hl, ↓reduceIte]

/-- The stop of the probe from distance `d` with `f` steps: some distance `d''` in `[d, d + f]`, every slot
before it occupied by another key, and (when the steps did not run out) an empty slot or the key's slot. -/
theorem stopAux_path (t : XImg) (h : Nat) : ∀ f d, ∃ d'', d ≤ d'' ∧ d'' ≤ d + f ∧
    t.stopAux h f d = t.walk (t.home h) d'' ∧
    (d'' < d + f → t.slot (t.walk (t.home h) d'') = 0#64 ∨ lo32 (t.slot (t.walk (t.home h) d'')) = h) ∧
    ∀ d', d ≤ d' → d' < d'' → t.slot (t.walk (t.home h) d') ≠ 0#64 ∧ lo32 (t.slot (t.walk (t.home h) d')) ≠ h
  | 0, d => ⟨d, Nat.le_refl _, by omega, rfl, fun hlt => absurd hlt (by omega),
      fun _ h1 h2 => absurd h2 (by omega)⟩
  | f + 1, d => by
    by_cases hz : t.slot (t.walk (t.home h) d) = 0#64
    · exact ⟨d, Nat.le_refl _, by omega, stopAux_empty t hz, fun _ => Or.inl hz,
        fun _ h1 h2 => absurd h2 (by omega)⟩
    · by_cases hl : lo32 (t.slot (t.walk (t.home h) d)) = h
      · exact ⟨d, Nat.le_refl _, by omega, stopAux_hit t hz hl, fun _ => Or.inr hl,
          fun _ h1 h2 => absurd h2 (by omega)⟩
      · obtain ⟨d'', h1, h2, h3, h4, h5⟩ := stopAux_path t h f (d + 1)
        refine ⟨d'', by omega, by omega, ?_, fun hlt => h4 (by omega), ?_⟩
        · rw [stopAux_next t hz hl]; exact h3
        · intro d' h6 h7
          by_cases hd : d' = d
          · rw [hd]; exact ⟨hz, hl⟩
          · exact h5 d' (by omega) h7

/-- **The probe's stop in a table with an empty slot**: within `n` steps, at an empty slot or the key's slot,
through occupied slots of other keys. -/
theorem stop_path {t : XImg} (hok : XOK t) (h : Nat) : ∃ ds, ds < t.n ∧ t.stop h = t.walk (t.home h) ds ∧
    (t.slot (t.stop h) = 0#64 ∨ lo32 (t.slot (t.stop h)) = h) ∧
    ∀ d', d' < ds → t.slot (t.walk (t.home h) d') ≠ 0#64 ∧ lo32 (t.slot (t.walk (t.home h) d')) ≠ h := by
  obtain ⟨ds, -, h2, h3, h4, h5⟩ := stopAux_path t h t.n 0
  obtain ⟨de, hde, hze⟩ := XL.exists_empty hok (t.home h)
  have hds : ds ≤ de := by
    apply Nat.le_of_not_lt; intro hlt
    exact (h5 de (Nat.zero_le _) hlt).1 hze
  have hst : t.stop h = t.walk (t.home h) ds := h3
  refine ⟨ds, by omega, hst, ?_, fun d' hd' => h5 d' (Nat.zero_le _) hd'⟩
  rw [hst]; exact h4 (by omega)

theorem findAux_stopAux (t : XImg) {h i : Nat} : ∀ f d, t.findAux h f d = some i → t.stopAux h f d = i
  | 0, d, hf => by simp [findAux] at hf
  | f + 1, d, hf => by
    by_cases hz : t.slot (t.walk (t.home h) d) = 0#64
    · rw [XL.findAux_miss t hz] at hf; cases hf
    · by_cases hl : lo32 (t.slot (t.walk (t.home h) d)) = h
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
  · rw [ite_eq_left h3, ite_eq_left (show a ≤ j ∧ j < a + 4 by omega)]; split <;> rfl
  · rw [ite_eq_right h3]
    by_cases h2 : a + 2 = j
    · rw [ite_eq_left h2, ite_eq_left (show a ≤ j ∧ j < a + 4 by omega)]; split <;> rfl
    · rw [ite_eq_right h2]
      by_cases h1 : a + 1 = j
      · rw [ite_eq_left h1, ite_eq_left (show a ≤ j ∧ j < a + 4 by omega)]; split <;> rfl
      · rw [ite_eq_right h1]
        by_cases h0 : a = j
        · rw [ite_eq_left h0, ite_eq_left (show a ≤ j ∧ j < a + 4 by omega)]; split <;> rfl
        · rw [ite_eq_right h0, ite_eq_right (show ¬ (a ≤ j ∧ j < a + 4) by omega)]

/-- **A record slot after `setRec`**: the stored value at the slot written, the old field elsewhere. -/
theorem fld_setRec (recs : List (BitVec 64)) {x k : Nat} (v : Nat) (x' k' : Nat) (hk : k < 8) (hk' : k' < 8)
    (hlen : 4 * x + 3 < recs.length) :
    fld ((setRec recs x k v).getD (4 * x' + k' / 2) 0#64).toNat (32 * (k' % 2)) 32 =
      if x' = x ∧ k' = k then v % 2 ^ 32 else fld (recs.getD (4 * x' + k' / 2) 0#64).toNat (32 * (k' % 2)) 32 := by
  unfold setRec
  have hidx : 4 * x + k / 2 < recs.length := by omega
  have hb : 4 * (k % 2) + Width.bytes .W32 ≤ 8 := by
    show 4 * (k % 2) + 4 ≤ 8; omega
  by_cases hw : 4 * x' + k' / 2 = 4 * x + k / 2
  · rw [hw, List.getD_eq_getElem?_getD, List.getElem?_set_self hidx, Option.getD_some]
    by_cases hkk : k' = k
    · rw [hkk, ite_eq_left (show x' = x ∧ k = k from ⟨by omega, rfl⟩)]
      have := fld_putW_in' (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
        (lo := 32 * (k % 2)) (k := 32) hb (by omega) (by show _ ≤ _ + 32; omega)
      rw [this, show 32 * (k % 2) - 8 * (4 * (k % 2)) = 0 by omega, fld_zero_lo, BitVec.toNat_ofNat,
        Nat.mod_mod]
    · rw [ite_eq_right (show ¬ (x' = x ∧ k' = k) from fun hc => hkk hc.2)]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · have h1 : k' % 2 = 1 := by omega
        have := fld_putW_above (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
          (lo := 32 * (k' % 2)) (k := 32) hb (by show 8 * (4 * (k % 2) + 4) ≤ 32 * (k' % 2); omega)
        exact this
      · have h1 : k' % 2 = 0 := by omega
        have := fld_putW_below (recs.getD (4 * x + k / 2) 0#64) (BitVec.ofNat 32 v : Width.W32.type)
          (lo := 32 * (k' % 2)) (k := 32) hb (by omega)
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
  · have hc4 : 4 * t.top ≤ 4 * x' + k' / 2 ∧ 4 * x' + k' / 2 < 4 * t.top + 4 := by omega
    rw [ite_eq_left hc4, fld_zero64, ite_eq_left h1]
  · have hc4 : ¬ (4 * t.top ≤ 4 * x' + k' / 2 ∧ 4 * x' + k' / 2 < 4 * t.top + 4) := by omega
    rw [ite_eq_right hc4, ite_eq_right (show ¬ (x' = t.top ∧ k' = k) from fun hc => h1 hc.1),
      ite_eq_right (show ¬ (x' = t.top ∧ k' = k) from fun hc => h1 hc.1), ite_eq_right h1]

end XImg

/-! ## The invariant: the probe finds every key that is there -/

/-- **The probe of the key of an occupied slot finds that slot.** -/
theorem XInv.find_some {t : XImg} (hok : XOK t) (hinv : XInv t) {i : Nat} (hi : i < t.n) (hs : t.slot i ≠ 0#64) :
    t.find (lo32 (t.slot i)) = some i := by
  have _ := hok
  obtain ⟨d, hd, hw, hpre⟩ := hinv.path i hi hs
  have hz : t.slot (t.walk (t.home (lo32 (t.slot i))) d) ≠ 0#64 := by rw [hw]; exact hs
  have hl : lo32 (t.slot (t.walk (t.home (lo32 (t.slot i))) d)) = lo32 (t.slot i) := by rw [hw]
  have hpre' : ∀ d', d' < d → t.slot (t.walk (t.home (lo32 (t.slot i))) d') ≠ 0#64 ∧
      lo32 (t.slot (t.walk (t.home (lo32 (t.slot i))) d')) ≠ lo32 (t.slot i) := by
    intro d' hd'
    refine ⟨hpre d' hd', ?_⟩
    intro hl'
    have h1 := hinv.nodup _ _ (ConLecheX86.Prove.Kept.XGet.XL.walk_lt t _ _) hi (hpre d' hd') hs hl'
    have h2 := XImg.walk_inj t (y := t.home (lo32 (t.slot i))) (by omega) hd (h1.trans hw.symm)
    omega
  unfold XImg.find
  have := XImg.findAux_reach t hz hl hpre' d (t.n - d - 1) 0 (by omega)
  rw [show t.n - d - 1 + d + 1 = t.n by omega] at this
  rw [this, hw]

theorem XInv.find_iff {t : XImg} (hok : XOK t) (hinv : XInv t) {h i : Nat} :
    t.find h = some i ↔ i < t.n ∧ t.slot i ≠ 0#64 ∧ lo32 (t.slot i) = h := by
  constructor
  · exact XImg.find_spec
  · rintro ⟨hi, hs, hl⟩
    rw [← hl]; exact hinv.find_some hok hi hs

theorem XInv.find_none {t : XImg} (hok : XOK t) (hinv : XInv t) {h : Nat}
    (hno : ∀ i, i < t.n → t.slot i ≠ 0#64 → lo32 (t.slot i) ≠ h) : t.find h = none := by
  cases hf : t.find h with
  | none => rfl
  | some i =>
    have := (hinv.find_iff hok).mp hf
    exact absurd this.2.2 (hno i this.1 this.2.1)

/-- A non-empty stop slot: the probe hits there. -/
theorem XInv.find_of_stop {t : XImg} (hok : XOK t) (hinv : XInv t) {h : Nat} (hz : t.slot (t.stop h) ≠ 0#64) :
    t.find h = some (t.stop h) := by
  obtain ⟨_, _, _, hor, -⟩ := XImg.stop_path hok h
  have hl : lo32 (t.slot (t.stop h)) = h := hor.resolve_left hz
  have := hinv.find_some hok (XImg.stop_lt t h) hz
  rw [hl] at this; exact this

/-! ## The invariant is kept by `kr_x_put` -/

/-- Filling the empty stop slot of `h` with a word of key `h` and a fresh record index keeps `XInv`. -/
theorem XInv.of_fill {t t' : XImg} (hok : XOK t) (hinv : XInv t) {h : Nat} {w : BitVec 64}
    (hlg : t'.lg = t.lg) (hsl : ∀ i, t'.slot i = if i = t.stop h then w else t.slot i)
    (hz : t.slot (t.stop h) = 0#64) (hw0 : w ≠ 0#64) (hwl : lo32 w = h) (hwh : hi32 w = t.top) : XInv t' := by
  have hn : t'.n = t.n := XImg.n_congr hlg
  have hhome : ∀ x, t'.home x = t.home x := XImg.home_congr hlg
  have hwalk : ∀ x d, t'.walk x d = t.walk x d := XImg.walk_congr hlg
  obtain ⟨ds, hds, hsw, -, hpre⟩ := XImg.stop_path hok h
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
      refine ⟨ds, by rw [hn]; exact hds, by rw [hwalk, hhome, hi0, hsw], ?_⟩
      intro d' hd'
      rw [hwalk, hhome, hsl]
      have hne : t.walk (t.home h) d' ≠ t.stop h := by
        intro he
        rw [hsw] at he
        have := XImg.walk_inj t (by omega) hds he
        omega
      rw [ite_eq_right hne]; exact (hpre d' hd').1
    · have hsi' : t'.slot i = t.slot i := by rw [hsl, ite_eq_right hi0]
      rw [hsi'] at hsi ⊢
      obtain ⟨d, hd, hw, hp⟩ := hinv.path i hi hsi
      refine ⟨d, by rw [hn]; exact hd, by rw [hwalk, hhome]; exact hw, ?_⟩
      intro d' hd'
      rw [hwalk, hhome, hsl]
      split
      · exact hw0
      · exact hp d' hd'
  · intro i j hi hj hsi hsj hr
    rw [hn] at hi hj
    simp only [hsl] at hsi hsj hr
    by_cases hi0 : i = t.stop h <;> by_cases hj0 : j = t.stop h
    · exact hi0.trans hj0.symm
    · rw [ite_eq_left hi0] at hr; rw [ite_eq_right hj0] at hsj hr
      have := hok.idx j hj hsj; omega
    · rw [ite_eq_right hi0] at hsi hr; rw [ite_eq_left hj0] at hr
      have := hok.idx i hi hsi; omega
    · rw [ite_eq_right hi0] at hsi hr; rw [ite_eq_right hj0] at hsj hr
      exact hinv.rdist i j hi hj hsi hsj hr

/-- **`kr_x_put` keeps `XInv`.** -/
theorem XInv.putK {t : XImg} (hok : XOK t) (hinv : XInv t) (k h v : Nat) (hh : h < 2 ^ 32) :
    XInv (t.putK k h v) := by
  by_cases hz : t.slot (t.stop h) = 0#64
  · by_cases hc : t.count < t.limit ∧ t.top < t.rlim
    · have hrc := hok.rlim_le
      simp only [cXrec] at hrc
      have htop : t.top < 2 ^ 32 := by have := hc.2; omega
      have hjl : t.stop h < t.slots.length := by rw [hok.len]; exact XImg.stop_lt t h
      rw [XImg.putK_eq_new t hz hc]
      exact XInv.of_fill hok hinv rfl (fun i => XImg.slot_set t _ _ i hjl) hz
        (XImg.new_ne h t.top hh hok.top_pos (by have := hc.2; omega))
        (XImg.lo32_new h t.top hh htop) (XImg.hi32_new h t.top hh htop)
    · rw [XImg.putK_eq_full t hz hc]; exact hinv
  · rw [XImg.putK_eq_hit t hz]; exact ⟨hinv.nodup, hinv.path, hinv.rdist⟩

/-! ## `kr_x_get` after `kr_x_put` -/

open ConLecheX86.Prove.Kept.XGet in
/-- **`kr_x_get` after `kr_x_put`**: the value put (cut to 32 bits) for the key and record slot written, when
the put wrote (a hit, or a miss with room); the old answer for every other question. -/
theorem XImg.get_putK {t : XImg} (hok : XOK t) (hinv : XInv t) {k h v : Nat} (hh : h < 2 ^ 32) (hk : k < 8)
    (e : Bool) (f h' : Nat) (hh' : h' < 2 ^ 32) :
    (t.putK k h v).get e f h' = if h' = h ∧ XImg.xslot e f = some k ∧ ((t.find h).isSome ∨ (t.count < t.limit ∧ t.top < t.rlim)) then v % 2 ^ 32 else t.get e f h' := by
  have _ := hh'
  have hrl := hok.rlen
  have htl := hok.top_le
  have hrc := hok.rlim_le
  simp only [cXrec] at hrc
  rcases hx : XImg.xslot e f with _ | k'
  · rw [XL.get_none (t.putK k h v) hx, XL.get_none t hx]; simp
  have hk' : k' < 8 := by have := XL.xslot_lt hx; omega
  by_cases hz : t.slot (t.stop h) = 0#64
  · have hfh : t.find h = none := XImg.find_none_of_stop hz
    by_cases hc : t.count < t.limit ∧ t.top < t.rlim
    ·
      have htop : t.top < 2 ^ 30 := by have := hc.2; omega
      have hjl : t.stop h < t.slots.length := by rw [hok.len]; exact XImg.stop_lt t h
      have hokT := XOK.putK hok k h v hh
      have hinvT := XInv.putK hok hinv k h v hh
      have hP := XImg.putK_eq_new (k := k) (v := v) t hz hc
      have hlT : (t.putK k h v).lg = t.lg := by rw [hP]
      have hslT : ∀ i, (t.putK k h v).slot i =
          if i = t.stop h then BitVec.ofNat 64 (h + 2 ^ 32 * t.top) else t.slot i := by
        intro i; rw [hP]; exact XImg.slot_set t _ _ i hjl
      have hrT : (t.putK k h v).recs =
          XImg.setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
            (4 * t.top + 3) 0#64) t.top k v := by rw [hP]
      have hwl := XImg.lo32_new h t.top hh (by omega)
      have hwh := XImg.hi32_new h t.top hh (by omega)
      have hw0 := XImg.new_ne h t.top hh hok.top_pos (by omega)
      generalize t.putK k h v = T at hokT hinvT hlT hslT hrT ⊢
      have hnT : T.n = t.n := XImg.n_congr hlT
      have hrecT := XImg.recAt_new hrT hk (by omega)
      by_cases hhh : h' = h
      · rw [hhh]
        have hfT : T.find h = some (t.stop h) := by
          rw [hinvT.find_iff hokT, hslT, ite_eq_left (rfl : t.stop h = t.stop h), hnT]
          exact ⟨XImg.stop_lt t h, hw0, hwl⟩
        rw [XL.get_hit T hx hfT, hslT, ite_eq_left (rfl : t.stop h = t.stop h), hwh,
          hrecT t.top k' hk' (Nat.le_refl _), XL.get_miss t hx hfh]
        by_cases h2 : k' = k <;> simp [h2, hc]
      · simp only [hhh, false_and, ↓reduceIte]
        cases hf' : t.find h' with
        | none =>
          have hfT : T.find h' = none := by
            apply hinvT.find_none hokT
            intro i hi hs
            rw [hnT] at hi
            rw [hslT] at hs ⊢
            by_cases hi0 : i = t.stop h
            · rw [ite_eq_left hi0, hwl]; exact fun he => hhh he.symm
            · rw [ite_eq_right hi0] at hs ⊢
              intro hl
              have := (hinv.find_iff hok).mpr ⟨hi, hs, hl⟩
              rw [hf'] at this; cases this
          rw [XL.get_miss T hx hfT, XL.get_miss t hx hf']
        | some i =>
          obtain ⟨hi, hs, hl⟩ := XImg.find_spec hf'
          have hi0 : i ≠ t.stop h := by intro he; rw [he] at hs; exact hs hz
          have hsT : T.slot i = t.slot i := by rw [hslT, ite_eq_right hi0]
          have hfT : T.find h' = some i := by
            rw [hinvT.find_iff hokT, hsT, hnT]; exact ⟨hi, hs, hl⟩
          have hx' := hok.idx i hi hs
          have hne : hi32 (t.slot i) ≠ t.top := by omega
          rw [XL.get_hit T hx hfT, XL.get_hit t hx hf', hsT, hrecT _ k' hk' (by omega),
            ite_eq_right (show ¬ (hi32 (t.slot i) = t.top ∧ k' = k) from fun hc => hne hc.1), ite_eq_right hne]
    ·
      rw [XImg.putK_eq_full t hz hc]
      have hnc : ¬ (h' = h ∧ some k' = some k ∧ ((t.find h).isSome = true ∨ (t.count < t.limit ∧ t.top < t.rlim))) := by
        rintro ⟨-, -, hc' | hc'⟩
        · rw [hfh] at hc'; cases hc'
        · exact hc hc'
      rw [ite_eq_right hnc]
  ·
    have hf0 : t.find h = some (t.stop h) := hinv.find_of_stop hok hz
    have hx0 : hi32 (t.slot (t.stop h)) < t.top := hok.idx _ (XImg.stop_lt t h) hz
    have hP := XImg.putK_eq_hit (k := k) (v := v) t hz
    have hsT : (t.putK k h v).slots = t.slots := by rw [hP]
    have hlT : (t.putK k h v).lg = t.lg := by rw [hP]
    have hrT : (t.putK k h v).recs = XImg.setRec t.recs (hi32 (t.slot (t.stop h))) k v := by rw [hP]
    generalize t.putK k h v = T at hsT hlT hrT ⊢
    have hfT : ∀ x, T.find x = t.find x := XImg.find_congr hsT hlT
    have hrecT := XImg.recAt_setRec hrT hk (by omega)
    cases hf' : t.find h' with
    | none =>
      have hne : h' ≠ h := by rintro rfl; rw [hf0] at hf'; cases hf'
      have hfT' : T.find h' = none := by rw [hfT]; exact hf'
      rw [XL.get_miss T hx hfT', XL.get_miss t hx hf']
      simp only [hne, false_and, ↓reduceIte]
    | some i =>
      have hfT' : T.find h' = some i := by rw [hfT]; exact hf'
      rw [XL.get_hit T hx hfT', XL.get_hit t hx hf', XImg.slot_congr hsT, hrecT _ _ hk']
      by_cases hhh : h' = h
      · rw [hhh] at hf' ⊢
        rw [hf0] at hf'; cases hf'
        by_cases h2 : k' = k <;> simp [h2, hf0]
      · have hsp := XImg.find_spec hf'
        have hsp0 := XImg.find_spec hf0
        have hi0 : i ≠ t.stop h := by intro he; rw [he] at hsp; exact hhh (hsp.2.2.symm.trans hsp0.2.2)
        have hr0 : hi32 (t.slot i) ≠ hi32 (t.slot (t.stop h)) :=
          fun hr => hi0 (hinv.rdist _ _ hsp.1 hsp0.1 hsp.2.1 hsp0.2.1 hr)
        rw [ite_eq_right (show ¬ (hi32 (t.slot i) = hi32 (t.slot (t.stop h)) ∧ k' = k) from fun hc => hr0 hc.1)]
        simp only [hhh, false_and, ↓reduceIte]

/-! ## The empty X-map -/

/-- **The image of an empty X-map has `XInv`** (no occupied slot). -/
theorem XInv.empty (lg : Nat) (mbase rbase : BitVec 64) (limit : Nat) (recs : List (BitVec 64)) {rlim : Nat} :
    XInv ⟨mbase, lg, 0, limit, List.replicate (2 ^ lg) 0#64, rbase, 1, recs, rlim⟩ := by
  have hz : ∀ i, XImg.slot ⟨mbase, lg, 0, limit, List.replicate (2 ^ lg) 0#64, rbase, 1, recs, rlim⟩ i = 0#64 := by
    intro i
    simp only [XImg.slot, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  exact ⟨fun i _ _ _ hs _ _ => absurd (hz i) hs, fun i _ hs => absurd (hz i) hs,
    fun i _ _ _ hs _ _ => absurd (hz i) hs⟩

end ConLecheX86.Prove.Kept
