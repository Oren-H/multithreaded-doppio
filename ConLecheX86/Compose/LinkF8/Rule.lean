import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.Prove.View.Whole
import ConLecheX86.F2.Prove.Kept.RulePutC

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Kept ConLecheX86.Prove.View
open ConLecheX86.F2.Prove.Kept (driveOut putSlot)

namespace ConLecheX86.Compose.LinkF8

/-! ## Words -/

theorem keyW_toNat' {u v : Nat} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : (keyW u v).toNat = u + v * 2 ^ 32 := by
  unfold keyW
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
  lia

theorem keyW_ne_zero' {u v : Nat} (hu1 : 1 ≤ u) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : keyW u v ≠ 0#64 := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [keyW_toNat' hu hv] at h'
  simp at h'
  lia

theorem valW_toNat {cj v : Nat} (hcj : cj < 2 ^ 32) (hv : v < 2 ^ 32) :
    (BitVec.ofNat 64 (cj + v * 2 ^ 32)).toNat = cj + v * 2 ^ 32 := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
  lia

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
  · rintro rfl; rw [keyW_toNat' hc hus]; lia
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_toNat_eq
    rw [keyW_toNat' hc hus]
    lia

/-! ## The slot -/

/-- The slot equation for any multiplier word `H` and its value `C` (stated without the literal, so that no
step evaluates the 64-bit constant). -/
theorem rule_slot_gen (H : BitVec 64) (C : Nat) (hH : H.toNat = C) (lg : Nat) {c cj us : Nat} (hc : c < 2 ^ 32)
    (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    (((keyW c us * H) ^^^ BitVec.ofNat 64 cj) * H).toNat / 2 ^ (64 - lg) =
      (((c + 2 ^ 32 * us) * C % 2 ^ 64 ^^^ cj) * C % 2 ^ 64) >>> (64 - lg) := by
  rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_mul, keyW_toNat' hc hus,
    BitVec.toNat_ofNat, hH, Nat.mod_eq_of_lt (show cj < 2 ^ 64 by lia), Nat.mul_comm us (2 ^ 32)]

theorem HCB_toNat : HCB.toNat = hcBin := rfl

/-- **The machine's slot of a rule key is the model's cell** (`ruleSlot`). -/
theorem rule_slot_eq {t : DImg} {m : Nat} (hl : t.lg = m) {c cj us : Nat} (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32)
    (hus : us < 2 ^ 32) : t.slotOf (ruleHash c cj us) = ruleSlot m (c, cj, us) := by
  subst hl
  unfold DImg.slotOf ruleSlot hcTop ruleHash
  exact rule_slot_gen HCB hcBin HCB_toNat t.lg hc hcj hus

theorem key_iff {a b : BitVec 64} {c cj us : Nat} (hc : c < 2 ^ 32) (hus : us < 2 ^ 32) :
    (lo32 a, lo32 b, hi32 a) = (c, cj, us) ↔ a = keyW c us ∧ b.toNat % 2 ^ 32 = cj := by
  rw [eq_keyW_iff hc hus, ← lo32_eq]
  simp only [Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

theorem spare_find {M : RuleSpare.Places} {t : DImg} (hM : ∀ i, i < 32768 → M[i]? = ruleCellOf t i) {c cj us : Nat} (hc1 : 1 ≤ c) (hc : c < 2 ^ 32) (hus : us < 2 ^ 32) :
    ∀ {n p : Nat}, p < 32768 → ConLecheX86.F2.Prove.Kept.Spare.spFind t (keyW c us) cj n p = match RuleSpare.find M (c, cj, us) n p with | none => 0 | some v => v
  | 0, _, _ => rfl
  | n + 1, p, hp => by
    unfold ConLecheX86.F2.Prove.Kept.Spare.spFind RuleSpare.find
    rw [hM p hp]
    unfold ruleCellOf DImg.w0 DImg.w1
    dsimp only
    split
    · rfl
    · dsimp only
      by_cases hk : t.ws.getD (2 * p) 0#64 = keyW c us ∧ (t.ws.getD (2 * p + 1) 0#64).toNat % 2 ^ 32 = cj
      · rw [ite_eq_left hk, ite_eq_left ((key_iff hc hus).mpr hk), hi32_eq]
      · rw [ite_eq_right hk, ite_eq_right fun e => hk ((key_iff hc hus).mp e)]
        exact spare_find hM hc1 hc hus (RuleSpare.next_lt hp)

/-! ## The read -/

/-- **`rule_get`'s answer is the model's probe** (`ruleBody`): the body on `some`, 0 on `none`. -/
theorem rule_read_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    ruleRead r c cj us = match σ.ruleBody.get? (c, cj, us) with | none => 0 | some v => v := by
  have hs := rule_slot_eq hr.rlg hc hcj hus
  have hlt : r.slotOf (ruleHash c cj us) < r.cap := slotOf_lt _ _ (by have := hr.rshape.lg_le; lia)
  have hcell := hr.rule (r.slotOf (ruleHash c cj us))
  rw [if_pos (show _ < 2 ^ r.lg from hlt)] at hcell
  have hsp := spare_find (cj := cj) hr.spare.2 hc1 hc hus (n := 16) (RuleSpare.start_lt (r.slotOf (ruleHash c cj us)))
  have hsg : RuleSpare.find σ.spareC (c, cj, us) 16 (RuleSpare.start (r.slotOf (ruleHash c cj us))) = σ.spareGet (c, cj, us) := by
    unfold RState.spareGet; rw [hs]
  rw [hsg] at hsp
  unfold ruleRead
  show _ = match (match σ.ruleC[ruleSlot σ.sideLog (c, cj, us)]? with
    | some (k', b) => if k' == (c, cj, us) then some b else σ.spareGet (c, cj, us)
    | none => σ.spareGet (c, cj, us)) with | none => 0 | some v => v
  rw [← hs, hcell, hsp]
  unfold ruleCellOf DImg.w0 DImg.w1
  generalize r.slotOf (ruleHash c cj us) = i
  dsimp only
  by_cases h0 : r.ws.getD (2 * i) 0#64 = 0#64
  · rw [ite_eq_right (c := r.ws.getD (2 * i) 0#64 = keyW c us ∧ (r.ws.getD (2 * i + 1) 0#64).toNat % 2 ^ 32 = cj) fun h => keyW_ne_zero' hc1 hc hus (h.1.symm.trans h0), ite_eq_left h0]
  · rw [ite_eq_right h0]
    dsimp only
    by_cases hk : r.ws.getD (2 * i) 0#64 = keyW c us ∧ (r.ws.getD (2 * i + 1) 0#64).toNat % 2 ^ 32 = cj
    · rw [ite_eq_left hk, ite_eq_left (beq_iff_eq.mpr ((key_iff hc hus).mpr hk)), hi32_eq]
    · rw [ite_eq_right hk, ite_eq_right fun e => hk ((key_iff hc hus).mp (beq_iff_eq.mp e))]

/-! ## The write -/

theorem getD_put_w0 {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) :
    (t.put i a b).ws.getD (2 * i) 0#64 = a := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show 2 * i ≠ 2 * i + 1 by lia, show 2 * i < t.ws.length by lia]

theorem getD_put_w1 {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) :
    (t.put i a b).ws.getD (2 * i + 1) 0#64 = b := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [hi]

theorem getD_put_other {t : DImg} {i j : Nat} {a b : BitVec 64} (hj : j ≠ i) (e : Nat) (he : e < 2) :
    (t.put i a b).ws.getD (2 * j + e) 0#64 = t.ws.getD (2 * j + e) 0#64 := by
  unfold DImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [if_neg (by lia), if_neg (by lia)]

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

theorem cell_put {t : DImg} {p : Nat} (hl : 2 * p + 1 < t.ws.length) {a b : BitVec 64} (ha : a ≠ 0#64) : ruleCellOf (t.put p a b) p = some ((lo32 a, lo32 b, hi32 a), hi32 b) := by
  unfold ruleCellOf
  rw [getD_put_w0 hl, getD_put_w1 hl]
  exact ite_eq_right ha

theorem spare_keep {a b : BitVec 64} (ha : a ≠ 0#64) : ∀ {n p : Nat} {M : RuleSpare.Places} {t : DImg}, t.ws.length = 65536 → (∀ i, i < 32768 → M[i]? = ruleCellOf t i) → p < 32768 →
    match ConLecheX86.F2.Prove.Kept.Spare.spKeep t a b n p with
    | none => RuleSpare.keep M (lo32 a, lo32 b, hi32 a) (hi32 b) n p = none
    | some t' => t'.ws.length = 65536 ∧ ∃ M', RuleSpare.keep M (lo32 a, lo32 b, hi32 a) (hi32 b) n p = some M' ∧ ∀ i, i < 32768 → M'[i]? = ruleCellOf t' i
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, p, M, t, hl, hM, hp => by
    have hp2 : 2 * p + 1 < t.ws.length := by lia
    have h0 := hM p hp
    unfold ConLecheX86.F2.Prove.Kept.Spare.spKeep RuleSpare.keep
    rw [h0]
    by_cases e0 : t.w0 p = 0#64
    · have hc : ruleCellOf t p = none := by unfold ruleCellOf; exact ite_eq_left e0
      rw [ite_eq_left e0, hc]
      refine ⟨by show ((t.ws.set _ _).set _ _).length = _; rw [List.length_set, List.length_set]; exact hl, _, rfl, fun i hi => ?_⟩
      rw [Std.HashMap.getElem?_insert]
      by_cases e : p = i
      · subst e; rw [ite_eq_left (beq_self_eq_true _), cell_put hp2 ha]
      · rw [ite_eq_right (by simpa using e), ruleCellOf_put_other (Ne.symm e)]; exact hM i hi
    · have hc : ruleCellOf t p = some ((lo32 (t.w0 p), lo32 (t.w1 p), hi32 (t.w0 p)), hi32 (t.w1 p)) := by unfold ruleCellOf; exact ite_eq_right e0
      rw [ite_eq_right e0, hc]
      dsimp only
      have hk : (lo32 (t.w0 p), lo32 (t.w1 p), hi32 (t.w0 p)) = (lo32 a, lo32 b, hi32 a) ↔ t.w0 p = a ∧ (t.w1 p).toNat % 2 ^ 32 = b.toNat % 2 ^ 32 := by
        have hw : a = keyW (lo32 a) (hi32 a) := (eq_keyW_iff (by rw [lo32_eq]; lia) (by rw [hi32_eq]; have := a.isLt; lia)).mpr ⟨rfl, rfl⟩
        rw [key_iff (by rw [lo32_eq]; lia) (by rw [hi32_eq]; have := a.isLt; lia), ← hw, lo32_eq b]
      by_cases e1 : t.w0 p = a ∧ (t.w1 p).toNat % 2 ^ 32 = b.toNat % 2 ^ 32
      · rw [ite_eq_left e1, ite_eq_left (hk.mpr e1)]
        exact ⟨hl, M, rfl, hM⟩
      · rw [ite_eq_right e1, ite_eq_right fun h => e1 (hk.mp h)]
        exact spare_keep ha hl hM (RuleSpare.next_lt hp)

theorem rule_out_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {i c cj us : Nat} (hi : i < 2 ^ r.lg) (hc : c < 2 ^ 32) (hus : us < 2 ^ 32) :
    match driveOut r i (keyW c us) cj with
    | none => σ.dropRule i (c, cj, us) = σ.sleep
    | some s => s.ws.length = 65536 ∧ ∃ M, σ.dropRule i (c, cj, us) = { σ with spareC := M } ∧ ∀ j, j < 32768 → M[j]? = ruleCellOf s j := by
  have hcell := hr.rule i
  rw [ite_eq_left hi] at hcell
  unfold driveOut RState.dropRule
  rw [hcell]
  by_cases e0 : r.w0 i = 0#64
  · have hn : ruleCellOf r i = none := by unfold ruleCellOf; exact ite_eq_left e0
    rw [ite_eq_left (Or.inl e0), hn]
    exact ⟨hr.spare.1, σ.spareC, rfl, hr.spare.2⟩
  have hn : ruleCellOf r i = some ((lo32 (r.w0 i), lo32 (r.w1 i), hi32 (r.w0 i)), hi32 (r.w1 i)) := by unfold ruleCellOf; exact ite_eq_right e0
  rw [hn]
  dsimp only
  by_cases e1 : r.w0 i = keyW c us ∧ (r.w1 i).toNat % 2 ^ 32 = cj
  · rw [ite_eq_left (Or.inr e1), ite_eq_left ((key_iff hc hus).mpr e1)]
    exact ⟨hr.spare.1, σ.spareC, rfl, hr.spare.2⟩
  · rw [ite_eq_right (by rintro (h | h); exact e0 h; exact e1 h), ite_eq_right fun h => e1 ((key_iff hc hus).mp h)]
    have h := spare_keep (b := r.w1 i) e0 (n := 16) (p := RuleSpare.start i) (M := σ.spareC) (t := r.spares) hr.spare.1 hr.spare.2 (RuleSpare.start_lt i)
    revert h
    cases ConLecheX86.F2.Prove.Kept.Spare.spKeep r.spares (r.w0 i) (r.w1 i) 16 (RuleSpare.start i) with
    | none => intro h; dsimp only at h ⊢; rw [h]
    | some s => intro h; dsimp only at h ⊢; obtain ⟨h1, M, h2, h3⟩ := h; rw [h2]; exact ⟨h1, M, rfl, h3⟩

/-- **`rule_put`'s write is the model's `putRule`** (the whole view's `SideRel` after). -/
theorem rule_put_side {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us v : Nat} (hc1 : 1 ≤ c)
    (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) (hv : v < 2 ^ 32) :
    SideRel (σ.putRule (c, cj, us) v) (putSlot r (r.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + v * 2 ^ 32)) cj) q := by
  have hs := rule_slot_eq hr.rlg hc hcj hus
  have hlt : r.slotOf (ruleHash c cj us) < r.cap := slotOf_lt _ _ (by have := hr.rshape.lg_le; lia)
  have hout := rule_out_side (cj := cj) hr (show r.slotOf (ruleHash c cj us) < 2 ^ r.lg from hlt) hc hus
  have hcells : ∀ j, (σ.ruleC.insert (r.slotOf (ruleHash c cj us)) ((c, cj, us), v))[j]? =
      if j < 2 ^ r.lg then ruleCellOf (r.put (r.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + v * 2 ^ 32))) j else none := by
    intro j
    rw [Std.HashMap.getElem?_insert]
    by_cases he : r.slotOf (ruleHash c cj us) = j
    · subst he
      have hl2 : 2 * r.slotOf (ruleHash c cj us) + 1 < r.ws.length := by
        rw [hr.rshape.len]; unfold DImg.cap at hlt; lia
      rw [ite_eq_left (beq_self_eq_true _), ite_eq_left (show _ < 2 ^ r.lg from hlt), cell_put hl2 (keyW_ne_zero' hc1 hc hus)]
      have hk := (eq_keyW_iff (a := keyW c us) hc hus).mp rfl
      have e1 : (cj + v * 2 ^ 32) % 2 ^ 32 = cj := by lia
      have e2 : (cj + v * 2 ^ 32) / 2 ^ 32 = v := by lia
      rw [hk.1, hk.2, lo32_eq, hi32_eq, valW_toNat hcj hv, e1, e2]
    · rw [ite_eq_right (by simpa using he), ruleCellOf_put_other (Ne.symm he)]
      exact hr.rule j
  have hd := dok_put hr.rshape (r.slotOf (ruleHash c cj us)) (keyW c us) (BitVec.ofNat 64 (cj + v * 2 ^ 32))
  unfold putSlot RState.putRule
  rw [← hs]
  revert hout
  cases driveOut r (r.slotOf (ruleHash c cj us)) (keyW c us) cj with
  | none =>
    intro h
    dsimp only at h
    rw [h]
    exact ⟨hr.rlg, hr.qlg, ⟨hd.lg_pos, hd.lg_le, hd.len⟩, hr.qshape, hcells, hr.leqv, hr.spare⟩
  | some s =>
    intro h
    dsimp only at h
    obtain ⟨h1, M, h2, h3⟩ := h
    rw [h2]
    exact ⟨hr.rlg, hr.qlg, ⟨hd.lg_pos, hd.lg_le, hd.len⟩, hr.qshape, hcells, hr.leqv, h1, h3⟩

theorem rule_put_sleeps {σ : RState} {r q : DImg} (hr : SideRel σ r q) {c cj us v : Nat} (hc : c < 2 ^ 32) (hcj : cj < 2 ^ 32) (hus : us < 2 ^ 32) :
    match driveOut r (r.slotOf (ruleHash c cj us)) (keyW c us) cj with
    | none => σ.putRule (c, cj, us) v = { σ.sleep with ruleC := σ.ruleC.insert (ruleSlot σ.sideLog (c, cj, us)) ((c, cj, us), v) }
    | some _ => ∃ M, σ.putRule (c, cj, us) v = { σ with spareC := M, ruleC := σ.ruleC.insert (ruleSlot σ.sideLog (c, cj, us)) ((c, cj, us), v) } := by
  have hs := rule_slot_eq hr.rlg hc hcj hus
  have hlt : r.slotOf (ruleHash c cj us) < r.cap := slotOf_lt _ _ (by have := hr.rshape.lg_le; lia)
  have hout := rule_out_side (cj := cj) hr (show r.slotOf (ruleHash c cj us) < 2 ^ r.lg from hlt) hc hus
  unfold RState.putRule
  rw [← hs]
  revert hout
  cases driveOut r (r.slotOf (ruleHash c cj us)) (keyW c us) cj with
  | none => intro h; dsimp only at h ⊢; rw [h]
  | some s => intro h; dsimp only at h ⊢; obtain ⟨-, M, h2, -⟩ := h; rw [h2]; exact ⟨M, rfl⟩

/-! ## The whole put: `rule_put`'s post is `putRuleBody`'s step -/

end ConLecheX86.Compose.LinkF8
