import ConLecheX86.Prove.Kept.ModelRel

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

/-! ## Local unfolding facts -/

private theorem mp_set_def (p : PairImg) (a b : Nat) :
    p.set a b = (HC * PairImg.key a b).toNat / 2 ^ (64 - p.lg) := rfl
private theorem mp_HC_toNat : HC.toNat = hcBin := rfl
private theorem mp_lo32 (w : BitVec 64) : lo32 w = w.toNat % 2 ^ 32 := X86WP.Heap.fld_zero_lo _ _
private theorem mp_hi32 (w : BitVec 64) : hi32 w = w.toNat / 2 ^ 32 := by
  show X86WP.Heap.fld w.toNat 32 32 = _
  rw [X86WP.Heap.fld_def]
  have := w.isLt
  exact Nat.mod_eq_of_lt (by omega)
private theorem mp_wayRead_def (p : PairImg) (o : Nat) (e : Bool) (a b : Nat) : p.wayRead o e a b =
    if p.word o = PairImg.key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = e.toNat then
      some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1)
    else none := rfl
private theorem mp_wayRead2_def (p : PairImg) (j : Nat) (e : Bool) (a b : Nat) : p.wayRead (4 * j + 2) e a b =
    if p.word (4 * j + 2) = PairImg.key a b ∧ X86WP.Heap.fld (p.word (4 * j + 3)).toNat 8 8 = e.toNat then
      some (X86WP.Heap.fld (p.word (4 * j + 3)).toNat 0 8 + 1)
    else none := rfl
private theorem mp_get_or (p : PairImg) (e : Bool) (a b : Nat) : p.get e a b =
    ((p.wayRead (4 * p.set a b) e a b).or (p.wayRead (4 * p.set a b + 2) e a b)).getD 0 := by
  delta PairImg.get
  generalize p.wayRead (4 * p.set a b) e a b = x
  generalize p.wayRead (4 * p.set a b + 2) e a b = y
  cases x <;> cases y <;> rfl
private theorem mp_put_n (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) : (p.put e a b r).n = p.n := rfl
private theorem mp_put_lg (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) : (p.put e a b r).lg = p.lg := rfl
private theorem mp_putBRaw_pairLog (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putBRaw e k r).pairLog = s.pairLog := rfl
private theorem mp_putBRaw_pair (s : RState) (e : Bool) (k : Handle × Handle) (r : Bool) :
    (s.putBRaw e k r).pair = s.pair.insert (pairSet s.pairLog k)
      (some ⟨k, e, r, 0⟩, (s.pair[pairSet s.pairLog k]?).bind Prod.fst) := by
  rw [M.putBRaw_def]
  show s.pair.insert _ _ = _
  congr 2
  cases s.pair[pairSet s.pairLog k]? with
  | none => rfl
  | some x => rfl

/-! ## The key qword -/

private theorem mp_key_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (PairImg.key a b).toNat = a + 2 ^ 32 * b := by
  show (BitVec.ofNat 64 (a + 2 ^ 32 * b)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mp_key_ne {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    PairImg.key a b ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [mp_key_toNat ha hb, BitVec.toNat_ofNat] at this
  omega

private theorem mp_key_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (w : BitVec 64) :
    w = PairImg.key a b ↔ (lo32 w = a ∧ hi32 w = b) := by
  rw [mp_lo32, mp_hi32, ← BitVec.toNat_inj, mp_key_toNat ha hb]
  have := w.isLt
  omega

set_option linter.unusedVariables false in
/-- **The machine's set is the model's.** -/
theorem PairImg.set_eq (p : PairImg) (hlg : p.lg ≤ 64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    p.set a b = pairSet p.lg (a, b) := by
  rw [mp_set_def, M.pairSet_def, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, mp_HC_toNat,
    mp_key_toNat ha hb, Nat.mul_comm hcBin]

/-! ## One way -/

private theorem mp_dec_succ (n : Nat) : decide (n + 1 = 2) = decide (n = 1) := by
  by_cases h : n = 1 <;> simp [h]

/-- One way of the machine answers as the model's way. -/
private theorem mp_way (kw vw : BitVec 64) (e : Bool) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32)
    (hv : kw ≠ 0#64 → (X86WP.Heap.fld vw.toNat 0 8 = 0 ∨ X86WP.Heap.fld vw.toNat 0 8 = 1) ∧
      X86WP.Heap.fld vw.toNat 8 8 ≤ 3 ∧ X86WP.Heap.fld vw.toNat 16 16 = 0) :
    ((if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = e.toNat then
        some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) = none ∧
      Way.at? (PairImg.wayOf kw vw) e (a, b) = none) ∨
    ∃ v, (if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = e.toNat then
        some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) = some v ∧ v ≠ 0 ∧
      Way.at? (PairImg.wayOf kw vw) e (a, b) = some (decide (v = 2)) := by
  have hk0 := mp_key_ne ha1 ha hb
  rw [PairImg.wayOf_def, M.wayAt_def]
  by_cases hz : kw = 0#64
  · left
    subst hz
    refine ⟨ite_eq_right (fun h => hk0 h.1.symm), ?_⟩
    rw [ite_eq_left rfl]
    rfl
  · obtain ⟨h12, hle, -⟩ := hv hz
    have f8 : X86WP.Heap.fld vw.toNat 8 1 = X86WP.Heap.fld vw.toNat 8 8 % 2 := by simp only [X86WP.Heap.fld_def]; omega
    have f9 : X86WP.Heap.fld vw.toNat 9 1 = X86WP.Heap.fld vw.toNat 8 8 / 2 % 2 := by
      simp only [X86WP.Heap.fld_def]; omega
    rw [ite_eq_right hz, f8, f9]
    generalize X86WP.Heap.fld vw.toNat 8 8 = tb at hle ⊢
    by_cases hc : kw = PairImg.key a b ∧ tb = e.toNat
    · right
      refine ⟨_, ite_eq_left hc, by omega, ?_⟩
      have hk := (mp_key_iff ha hb kw).1 hc.1
      rw [mp_dec_succ]
      show (if (lo32 kw, hi32 kw) == (a, b) && decide (tb % 2 = 1) == e &&
          (if tb / 2 % 2 = 0 then 0 else hi32 vw + 1) == 0 then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none) = _
      rw [ite_eq_left]
      have h2 := hc.2
      rw [hk.1, hk.2]
      subst h2
      cases e <;> simp
    · left
      refine ⟨ite_eq_right hc, ?_⟩
      show (if (lo32 kw, hi32 kw) == (a, b) && decide (tb % 2 = 1) == e &&
          (if tb / 2 % 2 = 0 then 0 else hi32 vw + 1) == 0 then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none) = _
      rw [ite_eq_right]
      intro h
      apply hc
      have hk := mp_key_iff ha hb kw
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
      refine ⟨hk.2 h.1.1, ?_⟩
      have h1 := h.2
      have h3 := h.1.2
      have ht : tb < 2 := by
        by_cases h9 : tb / 2 % 2 = 0
        · omega
        · rw [ite_eq_right h9] at h1; omega
      cases e <;> simp at h3 ⊢ <;> omega

/-- **`pm_get` answers the model's probe.** -/
theorem PairRel.get {s : RState} {p : PairImg} (hr : PairRel s p) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (e : Bool) : bdec (p.get e a b) = s.getB e (a, b) := by
  have hlg : p.lg ≤ 64 := by have := hr.ok.lg_le; omega
  have hj := PairImg.set_lt p a b
  rw [M.getB_def, ← hr.lg, ← PairImg.set_eq p hlg ha hb, hr.sets _ hj, PairImg.decSet_def, mp_get_or,
    mp_wayRead_def p (4 * p.set a b), mp_wayRead2_def]
  have hk0 := mp_key_ne ha1 ha hb
  have hv0 := hr.vals (2 * p.set a b) (by omega)
  have hv1 := hr.vals (2 * p.set a b + 1) (by omega)
  rw [show 2 * (2 * p.set a b) + 1 = 4 * p.set a b + 1 by omega,
    show 2 * (2 * p.set a b) = 4 * p.set a b by omega] at hv0
  rw [show 2 * (2 * p.set a b + 1) + 1 = 4 * p.set a b + 3 by omega,
    show 2 * (2 * p.set a b + 1) = 4 * p.set a b + 2 by omega] at hv1
  by_cases hz : p.word (4 * p.set a b) = 0#64 ∧ p.word (4 * p.set a b + 2) = 0#64
  · rw [ite_eq_left hz,
      ite_eq_right (show ¬ (p.word (4 * p.set a b) = PairImg.key a b ∧
        X86WP.Heap.fld (p.word (4 * p.set a b + 1)).toNat 8 8 = e.toNat) from
          fun h => hk0 (h.1.symm.trans hz.1)),
      ite_eq_right (show ¬ (p.word (4 * p.set a b + 2) = PairImg.key a b ∧
        X86WP.Heap.fld (p.word (4 * p.set a b + 3)).toNat 8 8 = e.toNat) from
          fun h => hk0 (h.1.symm.trans hz.2))]
    rfl
  · rw [ite_eq_right hz]
    dsimp only
    rcases mp_way _ _ e ha1 ha hb hv0 with ⟨hR0, hW0⟩ | ⟨v0, hR0, hv00, hW0⟩
    · rw [hR0, hW0]
      rcases mp_way _ _ e ha1 ha hb hv1 with ⟨hR1, hW1⟩ | ⟨v1, hR1, hv10, hW1⟩
      · rw [hR1, hW1]; rfl
      · rw [hR1, hW1]
        show bdec v1 = _
        rw [bdec_def, ite_eq_right hv10]
        rfl
    · rw [hR0, hW0]
      show bdec v0 = _
      rw [bdec_def, ite_eq_right hv00]
      rfl

private theorem mp_getP_or (p : PairImg) (e : Bool) (g a b : Nat) : p.getP e g a b =
    ((p.wayReadP (4 * p.set a b) e g a b).or (p.wayReadP (4 * p.set a b + 2) e g a b)).getD 0 := by
  delta PairImg.getP
  generalize p.wayReadP (4 * p.set a b) e g a b = x
  generalize p.wayReadP (4 * p.set a b + 2) e g a b = y
  cases x <;> cases y <;> rfl
private theorem mp_wayReadP_def (p : PairImg) (o : Nat) (e : Bool) (g a b : Nat) : p.wayReadP o e g a b =
    if p.word o = PairImg.key a b ∧ X86WP.Heap.fld (p.word (o + 1)).toNat 8 8 = 2 + e.toNat ∧
        hi32 (p.word (o + 1)) = g then some (X86WP.Heap.fld (p.word (o + 1)).toNat 0 8 + 1)
    else none := rfl

/-- One way of the machine answers in a phase as the model's way. -/
private theorem mp_wayP (kw vw : BitVec 64) (e : Bool) (g : Nat) {a b : Nat} (ha1 : 1 ≤ a)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hv : kw ≠ 0#64 → (X86WP.Heap.fld vw.toNat 0 8 = 0 ∨ X86WP.Heap.fld vw.toNat 0 8 = 1) ∧
      X86WP.Heap.fld vw.toNat 8 8 ≤ 3 ∧ X86WP.Heap.fld vw.toNat 16 16 = 0) :
    ((if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = 2 + e.toNat ∧ hi32 vw = g then
        some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) = none ∧
      Way.atG? (PairImg.wayOf kw vw) e (g + 1) (a, b) = none) ∨
    ∃ v, (if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = 2 + e.toNat ∧ hi32 vw = g then
        some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) = some v ∧ v ≠ 0 ∧
      Way.atG? (PairImg.wayOf kw vw) e (g + 1) (a, b) = some (decide (v = 2)) := by
  have hk0 := mp_key_ne ha1 ha hb
  rw [PairImg.wayOf_def, M.wayAtG_def]
  by_cases hz : kw = 0#64
  · left
    subst hz
    refine ⟨ite_eq_right (fun h => hk0 h.1.symm), ?_⟩
    rw [ite_eq_left rfl]
    rfl
  · obtain ⟨h12, hle, -⟩ := hv hz
    have f8 : X86WP.Heap.fld vw.toNat 8 1 = X86WP.Heap.fld vw.toNat 8 8 % 2 := by simp only [X86WP.Heap.fld_def]; omega
    have f9 : X86WP.Heap.fld vw.toNat 9 1 = X86WP.Heap.fld vw.toNat 8 8 / 2 % 2 := by
      simp only [X86WP.Heap.fld_def]; omega
    rw [ite_eq_right hz, f8, f9]
    generalize X86WP.Heap.fld vw.toNat 8 8 = tb at hle ⊢
    generalize hi32 vw = hv2
    by_cases hc : kw = PairImg.key a b ∧ tb = 2 + e.toNat ∧ hv2 = g
    · right
      refine ⟨_, ite_eq_left hc, by omega, ?_⟩
      have hk := (mp_key_iff ha hb kw).1 hc.1
      rw [mp_dec_succ]
      show (if (lo32 kw, hi32 kw) == (a, b) && decide (tb % 2 = 1) == e &&
          (if tb / 2 % 2 = 0 then 0 else hv2 + 1) == g + 1 then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none) = _
      rw [ite_eq_left]
      obtain ⟨-, h2, h3⟩ := hc
      rw [hk.1, hk.2]
      subst h2; subst h3
      cases e <;> simp
    · left
      refine ⟨ite_eq_right hc, ?_⟩
      show (if (lo32 kw, hi32 kw) == (a, b) && decide (tb % 2 = 1) == e &&
          (if tb / 2 % 2 = 0 then 0 else hv2 + 1) == g + 1 then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none) = _
      rw [ite_eq_right]
      intro h
      apply hc
      have hk := mp_key_iff ha hb kw
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
      have h1 := h.2
      have h3 := h.1.2
      by_cases h9 : tb / 2 % 2 = 0
      · rw [ite_eq_left h9] at h1; omega
      · rw [ite_eq_right h9] at h1
        refine ⟨hk.2 h.1.1, ?_, Nat.succ.inj h1⟩
        cases e <;> simp at h3 ⊢ <;> omega

/-- **The phase probe answers the model's.** -/
theorem PairRel.getP {s : RState} {p : PairImg} (hr : PairRel s p) {a b : Nat} (ha1 : 1 ≤ a)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e : Bool) : bdec (p.getP e s.lgen a b) = s.getP e (a, b) := by
  have hlg : p.lg ≤ 64 := by have := hr.ok.lg_le; omega
  have hj := PairImg.set_lt p a b
  rw [M.getP_def, ← hr.lg, ← PairImg.set_eq p hlg ha hb, hr.sets _ hj, PairImg.decSet_def, mp_getP_or,
    mp_wayReadP_def p (4 * p.set a b), mp_wayReadP_def p (4 * p.set a b + 2)]
  have hk0 := mp_key_ne ha1 ha hb
  have hv0 := hr.vals (2 * p.set a b) (by omega)
  have hv1 := hr.vals (2 * p.set a b + 1) (by omega)
  rw [show 2 * (2 * p.set a b) + 1 = 4 * p.set a b + 1 by omega,
    show 2 * (2 * p.set a b) = 4 * p.set a b by omega] at hv0
  rw [show 2 * (2 * p.set a b + 1) + 1 = 4 * p.set a b + 3 by omega,
    show 2 * (2 * p.set a b + 1) = 4 * p.set a b + 2 by omega] at hv1
  rw [show 4 * p.set a b + 2 + 1 = 4 * p.set a b + 3 from rfl]
  by_cases hz : p.word (4 * p.set a b) = 0#64 ∧ p.word (4 * p.set a b + 2) = 0#64
  · rw [ite_eq_left hz, ite_eq_right (fun h => hk0 (h.1.symm.trans hz.1)),
      ite_eq_right (fun h => hk0 (h.1.symm.trans hz.2))]
    rfl
  · rw [ite_eq_right hz]
    dsimp only
    rcases mp_wayP _ _ e _ ha1 ha hb hv0 with ⟨hR0, hW0⟩ | ⟨v0, hR0, hv00, hW0⟩
    · rw [hR0, hW0]
      rcases mp_wayP _ _ e _ ha1 ha hb hv1 with ⟨hR1, hW1⟩ | ⟨v1, hR1, hv10, hW1⟩
      · rw [hR1, hW1]; rfl
      · rw [hR1, hW1]
        show bdec v1 = _
        rw [bdec_def, ite_eq_right hv10]
        rfl
    · rw [hR0, hW0]
      show bdec v0 = _
      rw [bdec_def, ite_eq_right hv00]
      rfl

/-! ## The put -/

private theorem mp_hl {p : PairImg} (hok : PairOK p) (a b : Nat) : 4 * p.set a b + 3 < p.ws.length := by
  have hj := PairImg.set_lt p a b
  rw [hok.len]
  omega

private theorem mp_word_put_ne {p : PairImg} (hok : PairOK p) (e : Bool) {a b : Nat} (r : Bool) {i : Nat}
    (h : i < 4 * p.set a b ∨ 4 * p.set a b + 3 < i) : (p.put e a b r).word i = p.word i := by
  rw [PairImg.word_put p e a b r i (mp_hl hok a b), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem mp_word_put_0 {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) :
    (p.put e a b r).word (4 * p.set a b) = PairImg.key a b := by
  rw [PairImg.word_put p e a b r _ (mp_hl hok a b), ite_eq_left rfl]

private theorem mp_word_put_1 {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) :
    (p.put e a b r).word (4 * p.set a b + 1) = PairImg.val e r := by
  rw [PairImg.word_put p e a b r _ (mp_hl hok a b), ite_eq_right (by omega), ite_eq_left rfl]

private theorem mp_word_put_2 {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) :
    (p.put e a b r).word (4 * p.set a b + 2) = p.word (4 * p.set a b) := by
  rw [PairImg.word_put p e a b r _ (mp_hl hok a b), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem mp_word_put_3 {p : PairImg} (hok : PairOK p) (e : Bool) (a b : Nat) (r : Bool) :
    (p.put e a b r).word (4 * p.set a b + 3) = p.word (4 * p.set a b + 1) := by
  rw [PairImg.word_put p e a b r _ (mp_hl hok a b), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

/-- **`pm_put`'s write is the model's PAIR put.** -/
theorem PairRel.put {s : RState} {p : PairImg} (hr : PairRel s p) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (e r : Bool) : PairRel (s.putBRaw e (a, b) r) (p.put e a b r) := by
  have hlg : p.lg ≤ 64 := by have := hr.ok.lg_le; omega
  have hj := PairImg.set_lt p a b
  have hk0 := mp_key_ne ha1 ha hb
  have hok := hr.ok
  have hpair : (s.putBRaw e (a, b) r).pair = s.pair.insert (p.set a b)
      (some ⟨(a, b), e, r, 0⟩, (s.pair[p.set a b]?).bind Prod.fst) := by
    rw [mp_putBRaw_pair, ← hr.lg, ← PairImg.set_eq p hlg ha hb]
  refine
    { ok := PairOK.put hr.ok e a b r
      lg := by rw [mp_put_lg, mp_putBRaw_pairLog]; exact hr.lg
      sets := ?_
      big := ?_
      vals := ?_ }
  · intro j' hj'
    rw [mp_put_n] at hj'
    rw [hpair, Std.HashMap.getElem?_insert]
    by_cases hjj : j' = p.set a b
    · rw [hjj, ite_eq_left (beq_self_eq_true _), hr.sets _ hj]
      have hw : PairImg.wayOf (PairImg.key a b) (PairImg.val e r) = some ⟨(a, b), e, r, 0⟩ := by
        have f8 : X86WP.Heap.fld (PairImg.val e r).toNat 8 1 = e.toNat := by cases e <;> cases r <;> decide
        have f9 : X86WP.Heap.fld (PairImg.val e r).toNat 9 1 = 0 := by cases e <;> cases r <;> decide
        rw [PairImg.wayOf_def, ite_eq_right hk0, f8, f9, PairImg.val_byte, ite_eq_left rfl]
        have hk := (mp_key_iff ha hb (PairImg.key a b)).1 rfl
        rw [hk.1, hk.2]
        cases e <;> cases r <;> rfl
      have hR : (p.put e a b r).decSet (p.set a b) = some (some ⟨(a, b), e, r, 0⟩,
          PairImg.wayOf (p.word (4 * p.set a b)) (p.word (4 * p.set a b + 1))) := by
        rw [PairImg.decSet_def, mp_word_put_0 hok, mp_word_put_1 hok, mp_word_put_2 hok, mp_word_put_3 hok,
          ite_eq_right (show ¬ (PairImg.key a b = 0#64 ∧ p.word (4 * p.set a b) = 0#64) from fun h => hk0 h.1),
          hw]
      rw [hR, PairImg.decSet_def]
      by_cases hz : p.word (4 * p.set a b) = 0#64 ∧ p.word (4 * p.set a b + 2) = 0#64
      · rw [ite_eq_left hz, PairImg.wayOf_def, ite_eq_left hz.1]
        rfl
      · rw [ite_eq_right hz]
        rfl
    · rw [ite_eq_right (by simp only [beq_iff_eq]; exact Ne.symm hjj), hr.sets _ hj', PairImg.decSet_def p,
        PairImg.decSet_def, mp_word_put_ne hok e r (by omega), mp_word_put_ne hok e r (by omega),
        mp_word_put_ne hok e r (by omega), mp_word_put_ne hok e r (by omega)]
  · intro j' hj'
    rw [mp_put_n] at hj'
    rw [hpair, Std.HashMap.getElem?_insert, ite_eq_right (by simp only [beq_iff_eq]; omega)]
    exact hr.big j' hj'
  · intro o ho hw
    rw [mp_put_n] at ho
    by_cases h0 : 2 * o = 4 * p.set a b
    · rw [show 2 * o + 1 = 4 * p.set a b + 1 by omega, mp_word_put_1 hok, PairImg.val_byte,
        PairImg.val_tower]
      cases e <;> cases r <;> decide
    · by_cases h2 : 2 * o = 4 * p.set a b + 2
      · rw [h2, mp_word_put_2 hok] at hw
        rw [show 2 * o + 1 = 4 * p.set a b + 3 by omega, mp_word_put_3 hok]
        have := hr.vals (2 * p.set a b) (by omega)
          (by rw [show 2 * (2 * p.set a b) = 4 * p.set a b by omega]; exact hw)
        rwa [show 2 * (2 * p.set a b) + 1 = 4 * p.set a b + 1 by omega] at this
      · rw [mp_word_put_ne hok e r (by omega)] at hw
        rw [mp_word_put_ne hok e r (by omega)]
        exact hr.vals o ho hw

private theorem mp_word_putP_ne {p : PairImg} (hok : PairOK p) (e : Bool) {a b : Nat} (r : Bool) (g : Nat) {i : Nat}
    (h : i < 4 * p.set a b ∨ 4 * p.set a b + 3 < i) : (p.putP e a b r g).word i = p.word i := by
  rw [PairImg.word_putP p e a b r g i (mp_hl hok a b), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **`pm_put`'s write in a phase is the model's phase put.** -/
theorem PairRel.putP {s : RState} {p : PairImg} (hr : PairRel s p) (hg32 : s.lgen < 2 ^ 32)
    {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e r : Bool) :
    PairRel (s.putPRaw e (a, b) r) (p.putP e a b r s.lgen) := by
  have hlg : p.lg ≤ 64 := by have := hr.ok.lg_le; omega
  have hj := PairImg.set_lt p a b
  have hk0 := mp_key_ne ha1 ha hb
  have hok := hr.ok
  have hl := mp_hl hok a b
  have w0 : (p.putP e a b r s.lgen).word (4 * p.set a b) = PairImg.key a b := by
    rw [PairImg.word_putP p e a b r _ _ hl, ite_eq_left rfl]
  have w1 : (p.putP e a b r s.lgen).word (4 * p.set a b + 1) = PairImg.valP e r s.lgen := by
    rw [PairImg.word_putP p e a b r _ _ hl, ite_eq_right (by omega), ite_eq_left rfl]
  have w2 : (p.putP e a b r s.lgen).word (4 * p.set a b + 2) = p.word (4 * p.set a b) := by
    rw [PairImg.word_putP p e a b r _ _ hl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have w3 : (p.putP e a b r s.lgen).word (4 * p.set a b + 3) = p.word (4 * p.set a b + 1) := by
    rw [PairImg.word_putP p e a b r _ _ hl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  have hpair : (s.putPRaw e (a, b) r).pair = s.pair.insert (p.set a b)
      (some ⟨(a, b), e, r, s.lgen + 1⟩, (s.pair[p.set a b]?).bind Prod.fst) := by
    rw [M.putPRaw_def, ← hr.lg, ← PairImg.set_eq p hlg ha hb]
    show s.pair.insert _ _ = _
    congr 2
    cases s.pair[p.set a b]? with
    | none => rfl
    | some x => rfl
  have hhi : hi32 (PairImg.valP e r s.lgen) = s.lgen := by
    have h1 := Bool.toNat_le e
    have h2 := Bool.toNat_le r
    rw [mp_hi32, PairImg.valP_toNat e r hg32]; omega
  refine
    { ok := ⟨hok.lg_le, by simp only [PairImg.putP, List.length_set]; exact hok.len,
        by simp only [PairImg.putP, List.length_set]; exact hok.wrap⟩
      lg := hr.lg
      sets := ?_
      big := ?_
      vals := ?_ }
  · intro j' hj'
    have hj' : j' < p.n := hj'
    rw [hpair, Std.HashMap.getElem?_insert]
    by_cases hjj : j' = p.set a b
    · rw [hjj, ite_eq_left (beq_self_eq_true _), hr.sets _ hj]
      have hw : PairImg.wayOf (PairImg.key a b) (PairImg.valP e r s.lgen) = some ⟨(a, b), e, r, s.lgen + 1⟩ := by
        have hk := (mp_key_iff ha hb (PairImg.key a b)).1 rfl
        have f8 : X86WP.Heap.fld (PairImg.valP e r s.lgen).toNat 8 1 = e.toNat := by
          have h1 := Bool.toNat_le e
          have h2 := Bool.toNat_le r
          rw [PairImg.valP_toNat e r hg32, X86WP.Heap.fld_def]; omega
        have f9 : X86WP.Heap.fld (PairImg.valP e r s.lgen).toNat 9 1 = 1 := by
          have h1 := Bool.toNat_le e
          have h2 := Bool.toNat_le r
          rw [PairImg.valP_toNat e r hg32, X86WP.Heap.fld_def]; omega
        rw [PairImg.wayOf_def, ite_eq_right hk0, f8, f9, PairImg.valP_byte e r hg32, hhi, hk.1, hk.2,
          ite_eq_right (by decide)]
        cases e <;> cases r <;> rfl
      have hR : (p.putP e a b r s.lgen).decSet (p.set a b) = some (some ⟨(a, b), e, r, s.lgen + 1⟩,
          PairImg.wayOf (p.word (4 * p.set a b)) (p.word (4 * p.set a b + 1))) := by
        rw [PairImg.decSet_def, w0, w1, w2, w3,
          ite_eq_right (show ¬ (PairImg.key a b = 0#64 ∧ p.word (4 * p.set a b) = 0#64) from fun h => hk0 h.1), hw]
      rw [hR, PairImg.decSet_def]
      by_cases hz : p.word (4 * p.set a b) = 0#64 ∧ p.word (4 * p.set a b + 2) = 0#64
      · rw [ite_eq_left hz, PairImg.wayOf_def, ite_eq_left hz.1]
        rfl
      · rw [ite_eq_right hz]
        rfl
    · rw [ite_eq_right (by simp only [beq_iff_eq]; exact Ne.symm hjj), hr.sets _ hj', PairImg.decSet_def p,
        PairImg.decSet_def, mp_word_putP_ne hok e r _ (by omega), mp_word_putP_ne hok e r _ (by omega),
        mp_word_putP_ne hok e r _ (by omega), mp_word_putP_ne hok e r _ (by omega)]
  · intro j' hj'
    have hj' : p.n ≤ j' := hj'
    rw [hpair, Std.HashMap.getElem?_insert, ite_eq_right (by simp only [beq_iff_eq]; omega)]
    exact hr.big j' hj'
  · intro o ho hw
    have ho : o < 2 * p.n := ho
    by_cases h0 : 2 * o = 4 * p.set a b
    · rw [show 2 * o + 1 = 4 * p.set a b + 1 by omega, w1, PairImg.valP_byte e r hg32, PairImg.valP_tower e r hg32]
      refine ⟨by cases r <;> decide, by have := Bool.toNat_le e; omega, ?_⟩
      have h1 := Bool.toNat_le e
      have h2 := Bool.toNat_le r
      rw [PairImg.valP_toNat e r hg32, X86WP.Heap.fld_def]; omega
    · by_cases h2 : 2 * o = 4 * p.set a b + 2
      · rw [h2, w2] at hw
        rw [show 2 * o + 1 = 4 * p.set a b + 3 by omega, w3]
        have := hr.vals (2 * p.set a b) (by omega)
          (by rw [show 2 * (2 * p.set a b) = 4 * p.set a b by omega]; exact hw)
        rwa [show 2 * (2 * p.set a b) + 1 = 4 * p.set a b + 1 by omega] at this
      · rw [mp_word_putP_ne hok e r _ (by omega)] at hw
        rw [mp_word_putP_ne hok e r _ (by omega)]
        exact hr.vals o ho hw

/-! ## The other writes -/

/-- A state with the same PAIR and size keeps the relation. -/
private theorem mp_rel_of {s s' : RState} {p : PairImg} (hr : PairRel s p) (h1 : s'.pair = s.pair)
    (h2 : s'.pairLog = s.pairLog) : PairRel s' p :=
  { ok := hr.ok
    lg := h2 ▸ hr.lg
    sets := fun j hj => h1 ▸ hr.sets j hj
    big := fun j hj => h1 ▸ hr.big j hj
    vals := hr.vals }

private theorem mp_xPut_pair (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).pair = s.pair ∧ (s.xPut k f).pairLog = s.pairLog := by
  cases h : s.xrec[k]? with
  | some x => rw [M.xPut_some h]; exact ⟨rfl, rfl⟩
  | none => rw [M.xPut_none h]; split <;> exact ⟨rfl, rfl⟩

/-- A unary write leaves the PAIR. -/
theorem PairRel.putURaw {s : RState} {p : PairImg} (hr : PairRel s p) (e : Bool) (sl : Slot) (k v : Handle) :
    PairRel (s.putURaw e sl k v) p := by
  have h : (s.putURaw e sl k v).pair = s.pair ∧ (s.putURaw e sl k v).pairLog = s.pairLog := by
    cases e <;> cases sl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [M.putURaw_ff_whnf]; exact mp_xPut_pair _ _ _
    · exact ⟨rfl, rfl⟩
    · rw [M.putURaw_ff_inferIO]; exact mp_xPut_pair _ _ _
    · rw [M.putURaw_tt_whnfCore]; exact mp_xPut_pair _ _ _
    · exact ⟨rfl, rfl⟩
    · rw [M.putURaw_tt_whnf]; exact mp_xPut_pair _ _ _
    · rw [M.putURaw_tt_infer]; exact mp_xPut_pair _ _ _
    · rw [M.putURaw_tt_inferIO]; exact mp_xPut_pair _ _ _
  exact mp_rel_of hr h.1 h.2

theorem PairRel.store {s : RState} {p : PairImg} (hr : PairRel s p) (st : Store) :
    PairRel { s with store := st } p :=
  mp_rel_of hr rfl rfl

/-- A T15 write (`putLRaw`, the phase memo) leaves the PAIR. -/
theorem PairRel.putLRaw {s : RState} {p : PairImg} (hr : PairRel s p) (sid : Nat) (k v : Handle) :
    PairRel (s.putLRaw sid k v) p :=
  mp_rel_of hr rfl rfl

end ConLecheX86.Prove.Kept
