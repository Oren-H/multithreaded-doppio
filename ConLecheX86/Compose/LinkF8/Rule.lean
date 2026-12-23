import ConLecheX86.Prove.Kept.RuleGet
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View

namespace ConLecheX86.Compose.LinkF8

/-! ## Words -/

theorem keyW_toNat' {u v : Nat} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : (keyW u v).toNat = u + v * 2 ^ 32 := by
  unfold keyW
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
  omega

theorem keyW_ne_zero' {u v : Nat} (hu1 : 1 ≤ u) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : keyW u v ≠ 0#64 := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [keyW_toNat' hu hv] at h'
  simp at h'
  omega

theorem valW_toNat {cj v : Nat} (hcj : cj < 2 ^ 32) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 64 (cj + v * 2 ^ 32)).toNat = cj + v * 2 ^ 32 := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
  omega

theorem lo32_eq (a : BitVec 64) : lo32 a = a.toNat % 2 ^ 32 := by
  simp [lo32, X86WP.Heap.fld]

theorem hi32_eq (a : BitVec 64) : hi32 a = a.toNat / 2 ^ 32 := by
  simp only [hi32, X86WP.Heap.fld]
  have h := a.isLt
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact h))]

/-- A word is the key word of `(c, us)` exactly when its halves are `c` and `us`. -/
theorem eq_keyW_iff {a : BitVec 64} {c us : Nat} (hc : c < 2 ^ 32) (hus : us < 2 ^ 32) :
    a = keyW c us ↔ lo32 a = c ∧ hi32 a = us := by
  rw [lo32_eq, hi32_eq]
  have ha := a.isLt
  constructor
  · rintro rfl; rw [keyW_toNat' hc hus]; omega
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_toNat_eq
    rw [keyW_toNat' hc hus]
    omega

/-! ## The slot -/

/-- The slot equation for any multiplier word `H` and its value `C` (stated without the literal, so that no
step evaluates the 64-bit constant). -/
theorem rule_slot_gen (H : BitVec 64) (C : Nat) (hH : H.toNat = C) (lg : Nat) {c cj us : Nat} (hc : c < 2 ^ 32)
    (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    (((keyW c us * H) ^^^ BitVec.ofNat 64 cj) * H).toNat / 2 ^ (64 - lg) =
      (((c + 2 ^ 32 * us) * C % 2 ^ 64 ^^^ cj) * C % 2 ^ 64) >>> (64 - lg) := by
  rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_mul, keyW_toNat' hc hus,
    BitVec.toNat_ofNat, hH, Nat.mod_eq_of_lt (show cj < 2 ^ 64 by omega), Nat.mul_comm us (2 ^ 32)]

theorem HCB_toNat : HCB.toNat = hcBin := rfl

/-- **The machine's slot of a rule key is the model's cell** (`ruleSlot`). -/
theorem rule_slot_eq {t : DImg} {m : Nat} (hl : t.lg = m) {c cj us : Nat} (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32)
    (hus : us < 2 ^ 32) : t.slotOf (ruleHash c cj us) = ruleSlot m (c, cj, us) := by
  subst hl
  unfold DImg.slotOf ruleSlot hcTop ruleHash
  exact rule_slot_gen HCB hcBin HCB_toNat t.lg hc hcj hus

/-! ## The read -/

/-- **`rule_get`'s answer is the model's probe** (`ruleBody`): the body on `some`, 0 on `none`. -/
theorem rule_read_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    ruleRead r c cj us = match σ.ruleBody.get? (c, cj, us) with | none => 0 | some v => v := by
  have hs := rule_slot_eq hr.rlg hc hcj hus
  have hlt : r.slotOf (ruleHash c cj us) < r.cap := slotOf_lt _ _ (by have := hr.rshape.lg_le; omega)
  have hcell := hr.rule (r.slotOf (ruleHash c cj us))
  rw [if_pos (show _ < 2 ^ r.lg from hlt)] at hcell
  unfold ruleRead
  show _ = match (match σ.ruleC[ruleSlot σ.sideLog (c, cj, us)]? with
    | some (k', b) => if k' == (c, cj, us) then some b else none
    | none => none) with | none => 0 | some v => v
  rw [← hs, hcell]
  unfold ruleCellOf DImg.w0 DImg.w1
  generalize r.slotOf (ruleHash c cj us) = i
  generalize r.ws.getD (2 * i) 0#64 = a
  generalize r.ws.getD (2 * i + 1) 0#64 = b
  by_cases ha : a = 0#64
  · subst ha
    rw [if_pos rfl, if_neg]
    rintro ⟨h0, -⟩
    exact keyW_ne_zero' hc1 hc hus h0.symm
  · rw [if_neg ha]
    have hb := b.isLt
    by_cases hk : lo32 a = c ∧ lo32 b = cj ∧ hi32 a = us
    · obtain ⟨h1, h2, h3⟩ := hk
      have hkey : ((lo32 a, lo32 b, hi32 a) == (c, cj, us)) = true := by rw [h1, h2, h3]; exact beq_self_eq_true _
      simp only [hkey, ↓reduceIte]
      rw [if_pos ⟨(eq_keyW_iff hc hus).mpr ⟨h1, h3⟩, by rw [← lo32_eq]; exact h2⟩, hi32_eq]
    · have hkey : ((lo32 a, lo32 b, hi32 a) == (c, cj, us)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
        exact hk
      simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg]
      rintro ⟨h0, h1⟩
      obtain ⟨e1, e3⟩ := (eq_keyW_iff hc hus).mp h0
      exact hk ⟨e1, by rw [lo32_eq]; exact h1, e3⟩

/-! ## The write -/

theorem getD_put_w0 {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) :
    (t.put i a b).ws.getD (2 * i) 0#64 = a := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show 2 * i ≠ 2 * i + 1 by omega, show 2 * i < t.ws.length by omega]

theorem getD_put_w1 {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) :
    (t.put i a b).ws.getD (2 * i + 1) 0#64 = b := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [hi]

theorem getD_put_other {t : DImg} {i j : Nat} {a b : BitVec 64} (hj : j ≠ i) (e : Nat) (he : e < 2) :
    (t.put i a b).ws.getD (2 * j + e) 0#64 = t.ws.getD (2 * j + e) 0#64 := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [if_neg (by omega), if_neg (by omega)]

theorem ruleCellOf_put_other {t : DImg} {i j : Nat} {a b : BitVec 64} (hj : j ≠ i) :
    ruleCellOf (t.put i a b) j = ruleCellOf t j := by
  unfold ruleCellOf
  have h0 := getD_put_other (t := t) (a := a) (b := b) hj 0 (by decide)
  have h1 := getD_put_other (t := t) (a := a) (b := b) hj 1 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]

theorem dok_put {t : DImg} (hok : DOK t) (i : Nat) (a b : BitVec 64) : DOK (t.put i a b) := by
  refine ⟨hok.lg_pos, hok.lg_le, ?_⟩
  show ((t.ws.set (2 * i) a).set (2 * i + 1) b).length = 2 * 2 ^ t.lg
  rw [List.length_set, List.length_set]; exact hok.len

/-- **`rule_put`'s write is the model's `putRule`** (the whole view's `SideRel` after). -/
theorem rule_put_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us v : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) (hv : v < 2 ^ 32) :
    SideRel (σ.putRule (c, cj, us) v)
      (r.put (r.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + v * 2 ^ 32))) q := by
  have hs := rule_slot_eq hr.rlg hc hcj hus
  have hlt : r.slotOf (ruleHash c cj us) < r.cap := slotOf_lt _ _ (by have := hr.rshape.lg_le; omega)
  refine ⟨hr.rlg, hr.qlg, dok_put hr.rshape _ _ _, hr.qshape, ?_, hr.leqv⟩
  intro j
  show (σ.ruleC.insert (ruleSlot σ.sideLog (c, cj, us)) ((c, cj, us), v))[j]? = if j < 2 ^ r.lg then _ else none
  rw [Std.HashMap.getElem?_insert, ← hs]
  by_cases he : r.slotOf (ruleHash c cj us) = j
  · subst he
    have hl2 : 2 * r.slotOf (ruleHash c cj us) + 1 < r.ws.length := by
      rw [hr.rshape.len]; unfold DImg.cap at hlt; omega
    rw [if_pos (beq_self_eq_true _), if_pos (show _ < 2 ^ r.lg from hlt)]
    unfold ruleCellOf
    rw [getD_put_w0 hl2, getD_put_w1 hl2, if_neg (keyW_ne_zero' hc1 hc hus)]
    have hk := (eq_keyW_iff (a := keyW c us) hc hus).mp rfl
    have e1 : (cj + v * 2 ^ 32) % 2 ^ 32 = cj := by omega
    have e2 : (cj + v * 2 ^ 32) / 2 ^ 32 = v := by omega
    rw [hk.1, hk.2, lo32_eq, hi32_eq, valW_toNat hcj hv, e1, e2]
  · rw [if_neg (by simpa using he), ruleCellOf_put_other (Ne.symm he)]
    exact hr.rule j

/-! ## The whole put: `rule_put`'s post is `putRuleBody`'s step -/

end ConLecheX86.Compose.LinkF8
