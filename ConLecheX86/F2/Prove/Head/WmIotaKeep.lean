import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.Pilot.WordArrays

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.FrRk (RkAt RkTab PLACES PLACES_eq RK_WORDS RK_WORDS_eq)
open ConLecheX86.Link.Head (rkMul rkKey rkPlace rkPlace_lt rkSet)

namespace ConLecheX86.F2.Prove.F7.WmIota

noncomputable section

/-! ## The place, the key, the value -/

theorem mask_bits : ∀ i, i < 32 → (1048560#32).getLsbD i = decide (4 ≤ i ∧ i < 20) := by decide

/-- `shrq $44` and `andl $1048560`: sixteen times the upper sixteen bits. -/
theorem place_bits (v : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 44) &&& 1048560#32) = (v >>> 48) <<< 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h32 : i < 32
  · rw [mask_bits i h32]
    by_cases h4 : 4 ≤ i
    · by_cases h20 : i < 20
      · simp [h32, h4, h20, hi, show ¬ i < 4 by omega, show 48 + (i - 4) = 44 + i by omega]
      · simp [h32, h20, hi, show ¬ i < 4 by omega, BitVec.getLsbD_of_ge v (48 + (i - 4)) (by omega)]
    · simp [h4, show i < 4 by omega]
  · have : BitVec.getLsbD v (48 + (i - 4)) = false := BitVec.getLsbD_of_ge v _ (by omega)
    simp [h32, this]

/-- **The place's bytes from the key**, as the text computes them. -/
theorem rk_off {k : BitVec 64} {x : Nat} (h : k.toNat = x) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((k * 18446744072069020081#64) >>> 44) &&& 1048560#32) = BitVec.ofNat 64 (16 * rkPlace x) := by
  have hk : k = BitVec.ofNat 64 x := by rw [← h]; exact (BitVec.ofNat_toNat 64 k).symm ▸ (by simp)
  rw [place_bits]
  apply BitVec.eq_of_toNat_eq
  have hp := rkPlace_lt x
  have e : ((k * 18446744072069020081#64) >>> 48).toNat = rkPlace x := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hk]; rfl
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- **The key from the constructor's name and the node.** -/
theorem rk_key {c r : BitVec 64} {cj n : Nat} (hc : c.toNat = cj) (hr : r.toNat = n) (hc32 : cj < 2 ^ 32) (hr32 : n < 2 ^ 32) : ((c <<< 32) ||| r).toNat = rkKey n cj := by
  have e1 : (c <<< 32).toNat = 2 ^ 32 * cj := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hc]; omega
  rw [BitVec.toNat_or, e1, hr, ← Nat.two_pow_add_eq_or_of_lt hr32]
  unfold rkKey; omega

/-- **A rule's value**: the number of arguments, the number of fields, the body. -/
theorem rk_value {a f b : BitVec 64} {na nf bd : Nat} (ha : a.toNat = na) (hf : f.toNat = nf) (hb : b.toNat = bd) (hna : na < 2 ^ 16) (hnf : nf < 2 ^ 16) (hbd : bd < 2 ^ 32) :
    ((((a <<< 16) ||| f) <<< 32) ||| b).toNat = bd + nf * 2 ^ 32 + na * 2 ^ 48 := by
  have e1 : (a <<< 16).toNat = 2 ^ 16 * na := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha]; omega
  have e2 : ((a <<< 16) ||| f).toNat = 2 ^ 16 * na + nf := by rw [BitVec.toNat_or, e1, hf, ← Nat.two_pow_add_eq_or_of_lt hnf]
  have e3 : (((a <<< 16) ||| f) <<< 32).toNat = 2 ^ 32 * (2 ^ 16 * na + nf) := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e2]; omega
  rw [BitVec.toNat_or, e3, hb, ← Nat.two_pow_add_eq_or_of_lt hbd]
  omega

/-! ## What the two words say -/

/-- **The words written for a rule say the rule.** -/
theorem rkAt_rule {k v : BitVec 64} {r c b nf na : Nat} (hk : k.toNat = rkKey r c) (hv : v.toNat = b + nf * 2 ^ 32 + na * 2 ^ 48) (hr : 0 < r) (hr2 : r < 2 ^ 32) (hc : 0 < c)
    (hc2 : c < 2 ^ 32) (hb : b < 2 ^ 32) (hna : na < 2 ^ 16) (hle : nf ≤ na) : RkAt k v (some (.rule r c b nf na)) :=
  ⟨hr, hr2, hc, hc2, hb, Nat.lt_of_le_of_lt hle hna, hna, hk, hv, hle⟩

/-- **The words written for the short way say it.** -/
theorem rkAt_short {k v : BitVec 64} {r : Nat} (hk : k.toNat = r) (hr : 0 < r) (hr2 : r < 2 ^ 32) : RkAt k v (some (RkSlot.short r)) := ⟨hr, hr2, hk⟩

/-! ## The model's write -/

section Model

variable {fe : EnvV} {r cj b : Handle} {nf na : Nat} {σ : RState}

/-- The constructor has a link and its arguments fit: the entry. -/
theorem keep_yes (h1 : (fe.base.findH σ.store cj).isSome = true) (h2 : na ≤ 65535) : keepS fe r cj b nf na σ = rkSet σ (rkKey r cj) (.rule r cj b nf na) := by
  unfold keepS; rw [ite_eq_left ⟨h1, h2⟩]

/-- Else nothing. -/
theorem keep_no (h : fe.base.findH σ.store cj = none ∨ 65535 < na) : keepS fe r cj b nf na σ = σ := by
  unfold keepS
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · rw [h] at h1; exact Bool.false_ne_true h1
  · omega

end Model

/-! ## The cells -/

section Cells

/-- The table's words with the place `p` written. -/
def rkWs (p : Nat) (k v : BitVec 64) (ws : List (BitVec 64)) : List (BitVec 64) := (ws.set (2 * p) k).set (2 * p + 1) v

theorem rkWs_length (p : Nat) (k v : BitVec 64) (ws : List (BitVec 64)) : (rkWs p k v ws).length = ws.length := by rw [rkWs, List.length_set, List.length_set]

/-- A key's place lies in the table. -/
theorem rk_in {ws : List (BitVec 64)} (hl : ws.length = RK_WORDS) (x : Nat) : 2 * rkPlace x + 1 < ws.length := by
  have := rkPlace_lt x
  rw [hl, RK_WORDS_eq]; omega

/-- The table's words before and behind the place `p`. -/
def rkRest (S : BitVec 64) (p : Nat) (ws : List (BitVec 64)) : SepProp :=
  (rkAt S ↦₆₄* ws.take (2 * p)) ∗ ((rkAt S + BitVec.ofNat 64 (16 * p) + 16#64) ↦₆₄* ws.drop (2 * p + 2))

theorem rkRest_ws (S : BitVec 64) (p : Nat) (k v : BitVec 64) (ws : List (BitVec 64)) : rkRest S p (rkWs p k v ws) = rkRest S p ws := by
  unfold rkRest rkWs
  rw [List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]

theorem rk_addr (B : BitVec 64) (p : Nat) : B + BitVec.ofNat 64 (2 * p) * 8#64 = B + BitVec.ofNat 64 (16 * p) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rk_addr1 (S : BitVec 64) (o : BitVec 64) : rkAt S + o = S + o + 56623104#64 := by rw [rkAt_eq, BitVec.add_assoc, BitVec.add_comm 56623104#64 o, ← BitVec.add_assoc]

theorem rk_addr2 (a : BitVec 64) : a + 56623104#64 + 8#64 = a + 56623112#64 := by rw [BitVec.add_assoc]; rfl

theorem rk_addr3 (S o : BitVec 64) : S + o + 56623112#64 + 8#64 = rkAt S + o + 16#64 := by
  rw [rk_addr1, BitVec.add_assoc, BitVec.add_assoc (S + o)]; rfl

/-- Two words of a word list beside the rest. -/
theorem words_two (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a ↦₆₄* ws.take i) ∗ ((a + BitVec.ofNat 64 i * 8#64) ↦₆₄ ws.getD i 0#64) ∗ ((a + BitVec.ofNat 64 i * 8#64 + 8#64) ↦₆₄ ws.getD (i + 1) 0#64) ∗
      ((a + BitVec.ofNat 64 i * 8#64 + 8#64 + 8#64) ↦₆₄* ws.drop (i + 2))) := by
  rw [ConLecheX86.WordArrays.words_split a ws i (by omega)]
  congr 2
  rw [List.drop_eq_getElem_cons (show i + 1 < ws.length from hi), pointsToWords64_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem two_first (A B C D : SepProp) : (A ∗ B ∗ C ∗ D) = (B ∗ C ∗ A ∗ D) := by ac_rfl

/-- **The table as the place's two words beside the rest.** -/
theorem rk_words (S : BitVec 64) {p : Nat} {ws : List (BitVec 64)} (hp : 2 * p + 1 < ws.length) :
    (rkAt S ↦₆₄* ws) = (((S + BitVec.ofNat 64 (16 * p) + 56623104#64) ↦₆₄ ws.getD (2 * p) 0#64) ∗ ((S + BitVec.ofNat 64 (16 * p) + 56623112#64) ↦₆₄ ws.getD (2 * p + 1) 0#64) ∗ rkRest S p ws) := by
  rw [words_two (rkAt S) ws (2 * p) hp, rk_addr, rk_addr1, rk_addr2, rk_addr3]
  exact two_first _ _ _ _

end Cells

/-! ## The image behind the write -/

section Image

variable [XHost] {W : KView} (hs : W.Stk)

/-- The image with the key `x`'s place written. -/
def putRk (xc : KImg (KView.withEnv W)) (x : Nat) (k v : BitVec 64) : KImg (KView.withEnv W) := hs.setRks xc (rkWs (rkPlace x) k v (hs.rks xc))

/-- What the image's cells hold beside the place. -/
def rkOff (S B : BitVec 64) (xc : KImg (KView.withEnv W)) (x : Nat) : SepProp := hs.kRestR S B xc ∗ rkRest S (rkPlace x) (hs.rks xc)

omit [XHost] in
theorem place_cells {A B C D : SepProp} : (A ∗ B ∗ C ∗ D) = (B ∗ C ∗ A ∗ D) := by ac_rfl

/-- **The image's cells, the place's two words open.** -/
theorem kcells_at {fe : EnvV} {σ : RState} {xc : KImg (KView.withEnv W)} (hr : KRep (KView.withEnv W) fe xc σ) (S B : BitVec 64) (x : Nat) :
    KCells (KView.withEnv W) S B xc = (((S + BitVec.ofNat 64 (16 * rkPlace x) + 56623104#64) ↦₆₄ (hs.rks xc).getD (2 * rkPlace x) 0#64) ∗
      ((S + BitVec.ofNat 64 (16 * rkPlace x) + 56623112#64) ↦₆₄ (hs.rks xc).getD (2 * rkPlace x + 1) 0#64) ∗ rkOff hs S B xc x) := by
  rw [hs.kcells_rk, rk_words S (rk_in (hs.krep_rks hr).len x), rkOff]
  exact place_cells

/-- **And behind the write.** -/
theorem kcells_put {fe : EnvV} {σ : RState} {xc : KImg (KView.withEnv W)} (hr : KRep (KView.withEnv W) fe xc σ) (S B : BitVec 64) (x : Nat) (k v : BitVec 64) :
    KCells (KView.withEnv W) S B (putRk hs xc x k v) = (((S + BitVec.ofNat 64 (16 * rkPlace x) + 56623104#64) ↦₆₄ k) ∗
      ((S + BitVec.ofNat 64 (16 * rkPlace x) + 56623112#64) ↦₆₄ v) ∗ rkOff hs S B xc x) := by
  have hl := (hs.krep_rks hr).len
  have hp := rk_in hl x
  have e1 : (rkWs (rkPlace x) k v (hs.rks xc)).getD (2 * rkPlace x) 0#64 = k := by
    simp only [rkWs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
  have e2 : (rkWs (rkPlace x) k v (hs.rks xc)).getD (2 * rkPlace x + 1) 0#64 = v := by
    simp only [rkWs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by rw [List.length_set]; omega)]; rfl
  rw [putRk, hs.kcells_setRks, rk_words S (by rw [rkWs_length]; exact hp), e1, e2, rkRest_ws, rkOff]
  exact place_cells

/-- **The image behind the write stands for the state with the entry written.** -/
theorem krep_put {fe : EnvV} {σ : RState} {xc : KImg (KView.withEnv W)} (hr : KRep (KView.withEnv W) fe xc σ) {x : Nat} {k v : BitVec 64} {e : RkSlot} (ha : RkAt k v (some e))
    (hb : ∀ r c b nf na, e = .rule r c b nf na → (σ.store.viewE? b).isSome = true) : KRep (KView.withEnv W) fe (putRk hs xc x k v) (rkSet σ x e) := by
  have hp : rkPlace x < PLACES := by rw [PLACES_eq]; exact rkPlace_lt x
  refine hs.krep_setRks hr (((hs.krep_rks hr).put hp ha).congr fun q _ => ?_) fun p r c b nf na h => ?_
  · rw [Std.HashMap.getElem?_insert]
    by_cases h : rkPlace x = q
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [Std.HashMap.getElem?_insert] at h
    split at h
    · exact hb r c b nf na (Option.some.inj h)
    · exact hs.krep_rkLive hr p r c b nf na h

theorem kgeom_put {x0 xc : KImg (KView.withEnv W)} (h : KGeom (KView.withEnv W) x0 xc) (x : Nat) (k v : BitVec 64) : KGeom (KView.withEnv W) x0 (putRk hs xc x k v) :=
  hs.kgeom_setRks h (rkWs_length _ _ _ _)

include hs in
/-- **The place's two words may be read and written.** -/
theorem rk_wr {fe : EnvV} {σ : RState} {S B : BitVec 64} {xc : KImg (KView.withEnv W)} (hr : KRep (KView.withEnv W) fe xc σ) (h : KAcc (KView.withEnv W) S B xc) (x : Nat) :
    WrOK (S + BitVec.ofNat 64 (16 * rkPlace x) + 56623104#64) 8 ∧ WrOK (S + BitVec.ofNat 64 (16 * rkPlace x) + 56623112#64) 8 := by
  have h1 := hs.kacc_rks h
  have hp := rk_in (hs.krep_rks hr).len x
  have a1 := h1.sub (16 * rkPlace x) 8 (by omega)
  have a2 := h1.sub (16 * rkPlace x + 8) 8 (by omega)
  rw [rk_addr1] at a1
  refine ⟨a1, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, rk_addr1] at a2
  exact (rk_addr2 _) ▸ a2

end Image

end

end ConLecheX86.F2.Prove.F7.WmIota
