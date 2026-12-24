import ConLecheX86.Prove.Kept.ModelRel

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

open ConLecheX86.F2.Prove.Kept.PairTwo (Two PutPost numW keepMark LowOK)
open ConLecheX86.F2.Prove.Kept.PairFar (markW farW)
open ConLecheX86.F2.Prove.Kept.PairHome (HRel HImg Key stamp valW hBound)

namespace ConLecheX86.Prove.Kept

/-- The relation over the table whole, its map a part of it: the form the laws below are proved in. -/
private structure PRel (s : RState) (x : Two) : Prop where
  ok : x.OK
  lg : x.p.lg = s.pairLog
  sets : ∀ j, j < x.p.n → s.pair[j]? = x.p.decSet j
  big : ∀ j, x.p.n ≤ j → s.pair[j]? = none
  zero : ∀ o, o < 2 * x.p.n → x.p.word (2 * o) = 0#64 → x.p.word (2 * o + 1) = 0#64
  num : x.h.num = s.pnum
  map : x.m = s.second
  at2 : s.pair2At ≤ s.pnum

private theorem PairRel.two {s : RState} {p : PairImg} {h : HImg} (hr : PairRel s p h) : PRel s ⟨p, h, s.second⟩ :=
  ⟨hr.ok, hr.lg, hr.sets, hr.big, hr.zero, hr.num, rfl, hr.at2⟩

private theorem PRel.one {s : RState} {x : Two} (hr : PRel s x) : PairRel s x.p x.h :=
  ⟨by rw [← hr.map]; exact hr.ok, hr.lg, hr.sets, hr.big, hr.zero, hr.num, hr.at2⟩

/-! ## Local unfolding facts -/

private theorem mp_set_def (p : PairImg) (a b : Nat) :
    p.set a b = (18446744072069020081#64 * PairImg.key a b).toNat / 2 ^ 32 % 2 ^ p.lg := rfl
private theorem mp_K_toNat : (18446744072069020081#64).toNat = hcK32 := rfl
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
private theorem mp_vals {x : Two} (hok : x.OK) {o : Nat} (ho : o < 2 * x.p.n) :
    (X86WP.Heap.fld (x.p.word (2 * o + 1)).toNat 0 8 = 0 ∨ X86WP.Heap.fld (x.p.word (2 * o + 1)).toNat 0 8 = 1) ∧
      X86WP.Heap.fld (x.p.word (2 * o + 1)).toNat 8 8 ≤ 3 ∧ X86WP.Heap.fld (x.p.word (2 * o + 1)).toNat 16 16 = 0 := by
  obtain ⟨r, tag, ht, h⟩ := hok.ways o ho
  have hr := Bool.toNat_le r
  simp only [X86WP.Heap.fld_def]
  omega
private theorem mp_get_or (p : PairImg) (e : Bool) (a b : Nat) : p.get e a b =
    ((p.wayRead (4 * p.set a b) e a b).or (p.wayRead (4 * p.set a b + 2) e a b)).getD 0 := by
  delta PairImg.get
  generalize p.wayRead (4 * p.set a b) e a b = x
  generalize p.wayRead (4 * p.set a b + 2) e a b = y
  cases x <;> cases y <;> rfl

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
  rw [mp_set_def, M.pairSet_def, BitVec.toNat_mul, mp_K_toNat, mp_key_toNat ha hb]

/-! ## One way -/

private theorem mp_mark_toNat : markW.toNat = 2 ^ 64 - 1 := rfl

private theorem mp_key_ne_mark {a b : Nat} (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) : PairImg.key a b ≠ markW := by
  intro h
  have := congrArg BitVec.toNat h
  rw [mp_key_toNat (by omega) hb, mp_mark_toNat] at this
  omega

private theorem mp_ne_markKey {a b : Nat} (ha : a < 2 ^ 32 - 1) : ((a, b) : Handle × Handle) ≠ markKey := by
  intro h
  have h1 : a = 4294967295 := congrArg Prod.fst h
  omega

/-- The model's way of a word that is not 0. -/
private theorem mp_wayOf_num {kw vw : BitVec 64} (hz : kw ≠ 0#64) : ∃ w, PairImg.wayOf kw vw = some w ∧ w.num = hi32 vw ∧ (w.key = markKey ↔ kw = markW) := by
  rw [PairImg.wayOf_def, ite_eq_right hz]
  by_cases hm : kw = markW
  · rw [ite_eq_left hm]; exact ⟨_, rfl, rfl, fun _ => hm, fun _ => rfl⟩
  · rw [ite_eq_right hm]
    refine ⟨_, rfl, rfl, fun h => ?_, fun h => absurd h hm⟩
    have h1 : lo32 kw = 4294967295 := congrArg Prod.fst h
    have h2 : hi32 kw = 4294967295 := congrArg Prod.snd h
    rw [mp_lo32] at h1
    rw [mp_hi32] at h2
    refine BitVec.eq_of_toNat_eq ?_
    rw [mp_mark_toNat]; omega

private theorem mp_wayOf_zero (vw : BitVec 64) : PairImg.wayOf 0#64 vw = none := by rw [PairImg.wayOf_def, ite_eq_left rfl]

/-- One way of the machine answers as the model's way, for an entry of the generation `g'` (0: a lasting one). -/
private theorem mp_atG (kw vw : BitVec 64) (e : Bool) (g' : Nat) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32)
    (hle : X86WP.Heap.fld vw.toNat 8 8 ≤ 3) :
    Way.atG? (PairImg.wayOf kw vw) e g' (a, b) =
      if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 % 2 = e.toNat ∧ (if X86WP.Heap.fld vw.toNat 8 8 / 2 = 0 then 0 else hi32 vw + 1) = g'
      then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none := by
  have hk0 := mp_key_ne ha1 (Nat.lt_of_lt_of_le ha (by decide)) hb
  have hkm := mp_key_ne_mark ha hb
  rw [PairImg.wayOf_def, M.wayAtG_def]
  by_cases hz : kw = 0#64
  · rw [ite_eq_left hz, ite_eq_right (fun h => hk0 (h.1.symm.trans hz))]; rfl
  · rw [ite_eq_right hz]
    by_cases hm : kw = markW
    · rw [ite_eq_left hm, ite_eq_right (show ¬ (kw = PairImg.key a b ∧ _) from fun h => hkm (h.1.symm.trans hm))]
      show (if ((Way.mark (hi32 vw)).key == (a, b) && _ && _) = true then _ else none) = none
      rw [ite_eq_right]
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact mp_ne_markKey ha h.1.1.symm
    · rw [ite_eq_right hm]
      have f8 : X86WP.Heap.fld vw.toNat 8 1 = X86WP.Heap.fld vw.toNat 8 8 % 2 := by simp only [X86WP.Heap.fld_def]; omega
      have f9 : X86WP.Heap.fld vw.toNat 9 1 = X86WP.Heap.fld vw.toNat 8 8 / 2 % 2 := by simp only [X86WP.Heap.fld_def]; omega
      rw [f8, f9]
      generalize X86WP.Heap.fld vw.toNat 8 8 = tb at hle ⊢
      generalize hi32 vw = n
      have h9 : tb / 2 % 2 = tb / 2 := by omega
      rw [h9]
      show (if ((lo32 kw, hi32 kw) == (a, b) && decide (tb % 2 = 1) == e && (if tb / 2 = 0 then 0 else n + 1) == g') = true
        then some (decide (X86WP.Heap.fld vw.toNat 0 8 = 1)) else none) = _
      have hk := mp_key_iff (Nat.lt_of_lt_of_le ha (by decide)) hb kw
      have he : (decide (tb % 2 = 1) = e) ↔ tb % 2 = e.toNat := by
        cases e
        · simp only [decide_eq_false_iff_not, Bool.toNat_false]; omega
        · simp only [decide_eq_true_eq, Bool.toNat_true]
      by_cases hc : kw = PairImg.key a b ∧ tb % 2 = e.toNat ∧ (if tb / 2 = 0 then 0 else n + 1) = g'
      · rw [ite_eq_left hc, ite_eq_left]
        simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
        exact ⟨⟨hk.1 hc.1, he.2 hc.2.1⟩, hc.2.2⟩
      · rw [ite_eq_right hc, ite_eq_right]
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
        exact hc ⟨hk.2 h.1.1, he.1 h.1.2, h.2⟩

private theorem mp_dec_succ (n : Nat) : decide (n + 1 = 2) = decide (n = 1) := by
  by_cases h : n = 1 <;> simp [h]

/-- The code of an answer read back. -/
private def cod (o : Option Nat) : Option Bool := o.map fun v => decide (v = 2)

private theorem mp_way (kw vw : BitVec 64) (e : Bool) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32)
    (hle : X86WP.Heap.fld vw.toNat 8 8 ≤ 3) :
    Way.at? (PairImg.wayOf kw vw) e (a, b) =
      cod (if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = e.toNat then some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) := by
  show (if ((a, b) : Handle × Handle) = markKey then none else Way.atG? (PairImg.wayOf kw vw) e 0 (a, b)) = _
  rw [ite_eq_right (mp_ne_markKey ha), mp_atG kw vw e 0 ha1 ha hb hle]
  have he := Bool.toNat_le e
  by_cases hc : kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = e.toNat
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega, ite_eq_left (by omega)⟩]
    show _ = some (decide (_ + 1 = 2)); rw [mp_dec_succ]
  · rw [ite_eq_right hc, ite_eq_right]
    · rfl
    · rintro ⟨h1, h2, h3⟩
      refine hc ⟨h1, ?_⟩
      by_cases h4 : X86WP.Heap.fld vw.toNat 8 8 / 2 = 0
      · omega
      · rw [ite_eq_right h4] at h3; omega

private theorem mp_wayP (kw vw : BitVec 64) (e : Bool) (g : Nat) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32)
    (hle : X86WP.Heap.fld vw.toNat 8 8 ≤ 3) :
    Way.atG? (PairImg.wayOf kw vw) e (g + 1) (a, b) =
      cod (if kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = 2 + e.toNat ∧ hi32 vw = g then some (X86WP.Heap.fld vw.toNat 0 8 + 1) else none) := by
  rw [mp_atG kw vw e (g + 1) ha1 ha hb hle]
  have he := Bool.toNat_le e
  by_cases hc : kw = PairImg.key a b ∧ X86WP.Heap.fld vw.toNat 8 8 = 2 + e.toNat ∧ hi32 vw = g
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega, by rw [ite_eq_right (by omega), hc.2.2]⟩]
    show _ = some (decide (_ + 1 = 2)); rw [mp_dec_succ]
  · rw [ite_eq_right hc, ite_eq_right]
    · rfl
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : X86WP.Heap.fld vw.toNat 8 8 / 2 = 0
      · rw [ite_eq_left h4] at h3; omega
      · rw [ite_eq_right h4] at h3
        exact hc ⟨h1, by omega, Nat.succ.inj h3⟩

/-! ## A set -/

private theorem mp_cod_or {x y : Option Nat} (hx : ∀ v, x = some v → 1 ≤ v ∧ v ≤ 2) (hy : ∀ v, y = some v → 1 ≤ v ∧ v ≤ 2) :
    bdec ((x.or y).getD 0) = (cod x).or (cod y) ∧ (x.or y).getD 0 ≤ 2 := by
  cases x with
  | some v =>
    have h := hx v rfl
    exact ⟨by show bdec v = _; rw [bdec_def, ite_eq_right (by omega)]; rfl, h.2⟩
  | none =>
    cases y with
    | some v =>
      have h := hy v rfl
      exact ⟨by show bdec v = _; rw [bdec_def, ite_eq_right (by omega)]; rfl, h.2⟩
    | none => exact ⟨rfl, Nat.zero_le _⟩

/-- The model's set of a key: its two ways are the machine's. -/
private theorem mp_set {β : Type} {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (F : Option Way → Option Way → β) (d : β) (h0 : F none none = d) :
    (match s.pair[pairSet s.pairLog (a, b)]? with | some (w₀, w₁) => F w₀ w₁ | none => d) =
      F (PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1)))
        (PairImg.wayOf (x.p.word (4 * x.p.set a b + 2)) (x.p.word (4 * x.p.set a b + 3))) := by
  have hlg : x.p.lg ≤ 64 := by have := hr.ok.pair.lg_le; omega
  rw [← hr.lg, ← PairImg.set_eq x.p hlg ha hb, hr.sets _ (PairImg.set_lt x.p a b), PairImg.decSet_def]
  by_cases hz : x.p.word (4 * x.p.set a b) = 0#64 ∧ x.p.word (4 * x.p.set a b + 2) = 0#64
  · rw [ite_eq_left hz, hz.1, hz.2, mp_wayOf_zero, mp_wayOf_zero, h0]
  · rw [ite_eq_right hz]

private theorem mp_vals2 {x : Two} (hok : x.OK) (a b : Nat) :
    ((X86WP.Heap.fld (x.p.word (4 * x.p.set a b + 1)).toNat 0 8 ≤ 1 ∧ X86WP.Heap.fld (x.p.word (4 * x.p.set a b + 1)).toNat 8 8 ≤ 3)) ∧
      (X86WP.Heap.fld (x.p.word (4 * x.p.set a b + 3)).toNat 0 8 ≤ 1 ∧ X86WP.Heap.fld (x.p.word (4 * x.p.set a b + 3)).toNat 8 8 ≤ 3) := by
  have hj := PairImg.set_lt x.p a b
  have h0 := mp_vals hok (o := 2 * x.p.set a b) (by omega)
  have h1 := mp_vals hok (o := 2 * x.p.set a b + 1) (by omega)
  rw [show 2 * (2 * x.p.set a b) + 1 = 4 * x.p.set a b + 1 by omega] at h0
  rw [show 2 * (2 * x.p.set a b + 1) + 1 = 4 * x.p.set a b + 3 by omega] at h1
  omega

private theorem mp_some_le {c : Prop} [Decidable c] {n : Nat} (hn : n ≤ 1) : ∀ v, (if c then some (n + 1) else none) = some v → 1 ≤ v ∧ v ≤ 2 := by
  intro v h
  split at h
  · cases h; omega
  · cases h

/-- The sets' answer for a lasting entry. -/
private theorem PRel.get1 {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : bdec (x.p.get e a b) = s.getB e (a, b) ∧ x.p.get e a b ≤ 2 := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  obtain ⟨⟨h0, t0⟩, h1, t1⟩ := mp_vals2 hr.ok a b
  have hs : s.getB e (a, b) = (Way.at? (PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1))) e (a, b)).or
      (Way.at? (PairImg.wayOf (x.p.word (4 * x.p.set a b + 2)) (x.p.word (4 * x.p.set a b + 3))) e (a, b)) := by
    refine Eq.trans ?_ (mp_set hr ha' hb (fun w₀ w₁ => (Way.at? w₀ e (a, b)).or (Way.at? w₁ e (a, b))) none
      (by show (Way.at? none e (a, b)).or (Way.at? none e (a, b)) = none; unfold Way.at? Way.atG?; split <;> rfl))
    rw [M.getB_def]
    cases s.pair[pairSet s.pairLog (a, b)]? <;> rfl
  rw [hs, mp_way _ _ e ha1 ha hb t0, mp_way _ _ e ha1 ha hb t1, mp_get_or, mp_wayRead_def x.p (4 * x.p.set a b), mp_wayRead2_def]
  exact mp_cod_or (mp_some_le h0) (mp_some_le h1)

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

/-- The sets' answer for an entry of the present phase. -/
private theorem PRel.getP1 {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : bdec (x.p.getP e x.h.num a b) = s.getPS e (a, b) ∧ x.p.getP e x.h.num a b ≤ 2 := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  obtain ⟨⟨h0, t0⟩, h1, t1⟩ := mp_vals2 hr.ok a b
  have hs : s.getPS e (a, b) = (Way.atG? (PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1))) e (s.pnum + 1) (a, b)).or
      (Way.atG? (PairImg.wayOf (x.p.word (4 * x.p.set a b + 2)) (x.p.word (4 * x.p.set a b + 3))) e (s.pnum + 1) (a, b)) := by
    refine Eq.trans ?_ (mp_set hr ha' hb (fun w₀ w₁ => (Way.atG? w₀ e (s.pnum + 1) (a, b)).or (Way.atG? w₁ e (s.pnum + 1) (a, b))) none rfl)
    rw [M.getPS_def]
    cases s.pair[pairSet s.pairLog (a, b)]? <;> rfl
  rw [hs, mp_wayP _ _ e _ ha1 ha hb t0, mp_wayP _ _ e _ ha1 ha hb t1, mp_getP_or, mp_wayReadP_def x.p (4 * x.p.set a b), mp_wayReadP_def x.p (4 * x.p.set a b + 2),
    hr.num, show 4 * x.p.set a b + 2 + 1 = 4 * x.p.set a b + 3 from rfl]
  exact mp_cod_or (mp_some_le h0) (mp_some_le h1)

/-! ## The second home -/

/-- The set's mark is the model's. -/
private theorem PRel.marked {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    s.marked (a, b) = decide (x.Marked a b) := by
  have h := mp_set hr ha hb (fun _ w₁ => match w₁ with | some w => w.key == markKey | none => false) false rfl
  have h' : s.marked (a, b) = (match s.pair[pairSet s.pairLog (a, b)]? with
      | some (_, w₁) => (match w₁ with | some w => w.key == markKey | none => false) | none => false) := by
    unfold RState.marked
    cases s.pair[pairSet s.pairLog (a, b)]? with
    | none => rfl
    | some y => obtain ⟨w₀, w₁⟩ := y; cases w₁ <;> rfl
  refine h'.trans (h.trans ?_)
  show _ = decide (x.p.word (4 * x.p.set a b + 2) = markW)
  by_cases hz : x.p.word (4 * x.p.set a b + 2) = 0#64
  · rw [hz, mp_wayOf_zero]; rfl
  · obtain ⟨w, hw, -, hk⟩ := mp_wayOf_num (vw := x.p.word (4 * x.p.set a b + 3)) hz
    rw [hw]
    show (w.key == markKey) = _
    by_cases hm : x.p.word (4 * x.p.set a b + 2) = markW
    · rw [hk.2 hm, decide_eq_true hm]; exact beq_self_eq_true _
    · rw [decide_eq_false hm]; exact beq_eq_false_iff_ne.mpr fun h => hm (hk.1 h)

private theorem mp_farW (o : Option Bool) : bdec (farW o) = o ∧ farW o ≤ 2 := by
  cases o with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some r => cases r <;> exact ⟨rfl, by decide⟩

private theorem mp_two {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (e ph : Bool) {n t : Nat} {o : Option Bool}
    (ht : t = pairTag e ph) (hn : bdec n = o) (h2 : n ≤ 2) :
    bdec (if n = 0 ∧ x.Marked a b then farW x.m[(((a, b), t) : Key)]? else n) = o.or (s.getF e ph (a, b)) ∧
      (if n = 0 ∧ x.Marked a b then farW x.m[(((a, b), t) : Key)]? else n) ≤ 2 := by
  have hm := hr.marked ha hb
  unfold RState.getF
  rw [hm, ht, hr.map]
  subst hn
  by_cases h0 : n = 0
  · subst h0
    by_cases hk : x.Marked a b
    · rw [ite_eq_left ⟨rfl, hk⟩, ite_eq_left (decide_eq_true hk)]
      exact mp_farW _
    · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (by rw [decide_eq_false hk]; decide)]
      exact ⟨rfl, h2⟩
  · rw [ite_eq_right (fun h => h0 h.1), bdec_def, ite_eq_right h0]
    exact ⟨rfl, h2⟩

/-- **The look for a lasting entry answers the model's probe**: the sets, then the second home. -/
private theorem PRel.get {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : bdec (x.get e a b) = (s.getB e (a, b)).or (s.getF e false (a, b)) :=
  (mp_two hr (Nat.lt_of_lt_of_le ha (by decide)) hb e false (by unfold pairTag; simp) (hr.get1 ha1 ha hb e).1 (hr.get1 ha1 ha hb e).2).1

private theorem PRel.get_le {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : x.get e a b ≤ 2 :=
  (mp_two hr (Nat.lt_of_lt_of_le ha (by decide)) hb e false (by unfold pairTag; simp) (hr.get1 ha1 ha hb e).1 (hr.get1 ha1 ha hb e).2).2

/-- **The look for a phase entry answers the model's.** -/
private theorem PRel.getP {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : bdec (x.getP e a b) = s.getP e (a, b) :=
  (mp_two hr (Nat.lt_of_lt_of_le ha (by decide)) hb e true (by unfold pairTag; simp only [ite_true]; omega) (hr.getP1 ha1 ha hb e).1 (hr.getP1 ha1 ha hb e).2).1

private theorem PRel.getP_le {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1)
    (hb : b < 2 ^ 32) (e : Bool) : x.getP e a b ≤ 2 :=
  (mp_two hr (Nat.lt_of_lt_of_le ha (by decide)) hb e true (by unfold pairTag; simp only [ite_true]; omega) (hr.getP1 ha1 ha hb e).1 (hr.getP1 ha1 ha hb e).2).2

/-! ## The machine's words behind a put -/

private theorem mp_hl {p : PairImg} (hok : PairOK p) (a b : Nat) : 4 * p.set a b + 3 < p.ws.length := by
  have hj := PairImg.set_lt p a b
  rw [hok.len]
  omega

private theorem mp_set2 (ws : List (BitVec 64)) {j i : Nat} (u v : BitVec 64) (hl : j + 1 < ws.length) :
    ((ws.set j u).set (j + 1) v).getD i 0#64 = if i = j + 1 then v else if i = j then u else ws.getD i 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : i = j + 1
  · subst h1; simp [hl]
  by_cases h2 : i = j
  · subst h2; simp [show i < ws.length by omega]
  simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The words behind a shift. -/
theorem PairImg.word_putV (p : PairImg) (a b : Nat) (v : BitVec 64) (i : Nat) (hl : 4 * p.set a b + 3 < p.ws.length) :
    (ConLecheX86.F2.Prove.Kept.PmPut.putV p a b v).word i =
      if i = 4 * p.set a b + 1 then v else if i = 4 * p.set a b then PairImg.key a b
      else if i = 4 * p.set a b + 2 + 1 then p.word (4 * p.set a b + 1) else if i = 4 * p.set a b + 2 then p.word (4 * p.set a b) else p.word i := by
  show ((((p.ws.set (4 * p.set a b + 2) _).set (4 * p.set a b + 2 + 1) _).set (4 * p.set a b) _).set (4 * p.set a b + 1) v).getD i 0#64 = _
  rw [mp_set2 _ _ _ (by rw [List.length_set, List.length_set]; omega), mp_set2 _ _ _ (by omega)]
  rfl

/-- The words behind a put that keeps the mark. -/
theorem PairImg.word_keepMark (p : PairImg) (a b : Nat) (v : BitVec 64) (i : Nat) (hl : 4 * p.set a b + 3 < p.ws.length) :
    (keepMark p a b v).word i =
      if i = 4 * p.set a b + 1 then v else if i = 4 * p.set a b then PairImg.key a b else if i = 4 * p.set a b + 3 then numW (p.word (4 * p.set a b + 3)) 0 else p.word i := by
  show (((p.ws.set (4 * p.set a b + 3) _).set (4 * p.set a b) _).set (4 * p.set a b + 1) v).getD i 0#64 = _
  rw [mp_set2 _ _ _ (by rw [List.length_set]; omega)]
  by_cases h1 : i = 4 * p.set a b + 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : i = 4 * p.set a b
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases h3 : i = 4 * p.set a b + 3
      · rw [ite_eq_left h3, ite_eq_left h3.symm, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3), ← List.getD_eq_getElem?_getD]; rfl

theorem numW_toNat (v : BitVec 64) {n : Nat} (hn : n < 2 ^ 32) : (numW v n).toNat = v.toNat % 2 ^ 32 + 2 ^ 32 * n := by
  unfold numW
  rw [X86WP.Heap.putW_hi32, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  omega

/-! ## The put -/

private theorem mp_shift {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool)
    (hn : stamp (x.p.word (4 * x.p.set a b + 3)) ≠ x.h.num) :
    s.putWay e ph (a, b) r = { s with pair := s.pair.insert (x.p.set a b) (some ⟨(a, b), e, r, if ph then s.pnum + 1 else 0, s.pnum⟩,
      PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1))) } := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  have hlg : x.p.lg ≤ 64 := by have := hr.ok.pair.lg_le; omega
  have hset : pairSet s.pairLog (a, b) = x.p.set a b := by rw [← hr.lg, ← PairImg.set_eq x.p hlg ha' hb]
  have hs := hr.sets _ (PairImg.set_lt x.p a b)
  rw [PairImg.decSet_def] at hs
  unfold RState.putWay
  dsimp only
  rw [hset, hs]
  by_cases hz : x.p.word (4 * x.p.set a b) = 0#64 ∧ x.p.word (4 * x.p.set a b + 2) = 0#64
  · rw [ite_eq_left hz, hz.1, mp_wayOf_zero]
  · rw [ite_eq_right hz]
    by_cases hz2 : x.p.word (4 * x.p.set a b + 2) = 0#64
    · rw [hz2, mp_wayOf_zero]
    · obtain ⟨w, hw, hnum, -⟩ := mp_wayOf_num (vw := x.p.word (4 * x.p.set a b + 3)) hz2
      rw [hw]
      dsimp only
      rw [ite_eq_right]
      rw [hnum, mp_hi32, ← hr.num]
      exact hn

private theorem mp_tight {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool)
    (hn : stamp (x.p.word (4 * x.p.set a b + 3)) = x.h.num) :
    x.p.word (4 * x.p.set a b + 2) ≠ 0#64 ∧ ∃ w, PairImg.wayOf (x.p.word (4 * x.p.set a b + 2)) (x.p.word (4 * x.p.set a b + 3)) = some w ∧
      (w.key = markKey ↔ x.p.word (4 * x.p.set a b + 2) = markW) ∧
      s.putWay e ph (a, b) r = s.putTight (x.p.set a b) (PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1))) w
        ⟨(a, b), e, r, if ph then s.pnum + 1 else 0, s.pnum⟩ := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  have hlg : x.p.lg ≤ 64 := by have := hr.ok.pair.lg_le; omega
  have hj := PairImg.set_lt x.p a b
  have hset : pairSet s.pairLog (a, b) = x.p.set a b := by rw [← hr.lg, ← PairImg.set_eq x.p hlg ha' hb]
  have hs := hr.sets _ hj
  have hz2 : x.p.word (4 * x.p.set a b + 2) ≠ 0#64 := by
    intro h0
    have h1 := hr.zero (2 * x.p.set a b + 1) (by omega) (by rw [show 2 * (2 * x.p.set a b + 1) = 4 * x.p.set a b + 2 by omega]; exact h0)
    rw [show 2 * (2 * x.p.set a b + 1) + 1 = 4 * x.p.set a b + 3 by omega] at h1
    rw [h1] at hn
    have h2 := hr.ok.rel.num_pos
    have h3 : stamp 0#64 = 0 := rfl
    omega
  obtain ⟨w, hw, hnum, hk⟩ := mp_wayOf_num (vw := x.p.word (4 * x.p.set a b + 3)) hz2
  refine ⟨hz2, w, hw, hk, ?_⟩
  rw [PairImg.decSet_def, ite_eq_right (fun h => hz2 h.2), hw] at hs
  unfold RState.putWay
  dsimp only
  rw [hset, hs]
  dsimp only
  rw [ite_eq_left (show w.num = s.pnum by rw [hnum, mp_hi32, ← hr.num]; exact hn), ite_eq_left (show s.tight = true from decide_eq_true (Nat.succ_pos _))]

/-- The sets behind a shift: way 0 in way 1's place, the new way first. -/
private theorem PRel.shifted {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool) {t : Nat}
    (ht : t = pairTag e ph) :
    PRel { s with pair := s.pair.insert (x.p.set a b) (some ⟨(a, b), e, r, if ph then s.pnum + 1 else 0, s.pnum⟩,
      PairImg.wayOf (x.p.word (4 * x.p.set a b)) (x.p.word (4 * x.p.set a b + 1))) } { x with p := ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num) } := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  have hj := PairImg.set_lt x.p a b
  have hl := mp_hl hr.ok.pair a b
  have hk0 := mp_key_ne ha1 ha' hb
  have hkm := mp_key_ne_mark ha hb
  have ht4 : t < 4 := by rw [ht]; unfold pairTag; have := Bool.toNat_le e; split <;> omega
  have hrb := Bool.toNat_le r
  have hword := fun i => PairImg.word_putV x.p a b (valW r t x.h.num) i hl
  have hlt := hr.ok.rel.num_lt
  have hv : (valW r t x.h.num).toNat = r.toNat + 2 ^ 8 * t + 2 ^ 32 * x.h.num := ConLecheX86.F2.Prove.Kept.PairHome.valW_toNat r (by omega) hlt
  have hlow0 := hr.ok.ways (2 * x.p.set a b) (by omega)
  have hzero0 := hr.zero (2 * x.p.set a b) (by omega)
  rw [show 2 * (2 * x.p.set a b) + 1 = 4 * x.p.set a b + 1 by omega] at hlow0 hzero0
  rw [show 2 * (2 * x.p.set a b) = 4 * x.p.set a b by omega] at hzero0
  refine ⟨⟨?_, hr.ok.rel, ?_⟩, hr.lg, ?_, ?_, ?_, hr.num, hr.map, hr.at2⟩
  · exact ⟨hr.ok.pair.lg_le, by show (List.set _ _ _).length = _; simp only [List.length_set]; exact hr.ok.pair.len,
      by show _ + 8 * (List.set _ _ _).length < _; simp only [List.length_set]; exact hr.ok.pair.wrap⟩
  · intro o ho
    replace ho : o < 2 * x.p.n := ho
    show LowOK ((ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num)).word (2 * o + 1))
    rw [hword]
    by_cases h1 : 2 * o + 1 = 4 * x.p.set a b + 1
    · rw [ite_eq_left h1]; exact ⟨r, t, ht4, by rw [hv]; omega⟩
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      by_cases h3 : 2 * o + 1 = 4 * x.p.set a b + 2 + 1
      · rw [ite_eq_left h3]; exact hlow0
      · rw [ite_eq_right h3, ite_eq_right (by omega)]; exact hr.ok.ways o ho
  · intro j' hj'
    replace hj' : j' < x.p.n := hj'
    show (s.pair.insert _ _)[j']? = (ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num)).decSet j'
    rw [Std.HashMap.getElem?_insert]
    by_cases hjj : j' = x.p.set a b
    · have w0 := hword (4 * x.p.set a b)
      rw [ite_eq_right (by omega), ite_eq_left rfl] at w0
      have w1 := hword (4 * x.p.set a b + 1)
      rw [ite_eq_left rfl] at w1
      have w2 := hword (4 * x.p.set a b + 2)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at w2
      have w3 := hword (4 * x.p.set a b + 3)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at w3
      rw [hjj, ite_eq_left (beq_self_eq_true _), PairImg.decSet_def, w0, w1, w2, w3,
        ite_eq_right (show ¬ (PairImg.key a b = 0#64 ∧ x.p.word (4 * x.p.set a b) = 0#64) from fun h => hk0 h.1), PairImg.wayOf_def (PairImg.key a b),
        ite_eq_right hk0, ite_eq_right hkm]
      have hk := (mp_key_iff ha' hb (PairImg.key a b)).1 rfl
      have he := Bool.toNat_le e
      have f8 : X86WP.Heap.fld (valW r t x.h.num).toNat 8 1 = e.toNat := by
        rw [hv, ht, X86WP.Heap.fld_def]; unfold pairTag; split <;> omega
      have f9 : X86WP.Heap.fld (valW r t x.h.num).toNat 9 1 = if ph then 1 else 0 := by
        rw [hv, ht, X86WP.Heap.fld_def]; unfold pairTag; cases ph <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have f0 : X86WP.Heap.fld (valW r t x.h.num).toNat 0 8 = r.toNat := by rw [hv, X86WP.Heap.fld_def]; omega
      have fh : hi32 (valW r t x.h.num) = s.pnum := by rw [mp_hi32, hv, ← hr.num]; omega
      rw [f8, f9, f0, fh, hk.1, hk.2]
      cases ph <;> cases e <;> cases r <;> rfl
    · rw [ite_eq_right (by simp only [beq_iff_eq]; exact Ne.symm hjj), hr.sets _ hj', PairImg.decSet_def, PairImg.decSet_def]
      have hne : ∀ i, 4 * j' ≤ i → i < 4 * j' + 4 → (ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num)).word i = x.p.word i :=
        fun i h1 h2 => by rw [hword, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega)]
  · intro j' hj'
    replace hj' : x.p.n ≤ j' := hj'
    show (s.pair.insert _ _)[j']? = none
    rw [Std.HashMap.getElem?_insert, ite_eq_right (by simp only [beq_iff_eq]; omega)]
    exact hr.big j' hj'
  · intro o ho
    replace ho : o < 2 * x.p.n := ho
    show (ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num)).word (2 * o) = 0#64 →
      (ConLecheX86.F2.Prove.Kept.PmPut.putV x.p a b (valW r t x.h.num)).word (2 * o + 1) = 0#64
    rw [hword, hword]
    by_cases h0 : 2 * o = 4 * x.p.set a b
    · rw [ite_eq_right (by omega), ite_eq_left h0]; intro h; exact absurd h hk0
    · by_cases h2 : 2 * o = 4 * x.p.set a b + 2
      · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact hzero0
      · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hr.zero o ho

/-- The sets where the mark stays: the new way first, the mark at the number 0. -/
private theorem PRel.kept {s : RState} {x : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool) {t : Nat}
    (ht : t = pairTag e ph)
    (hm : x.p.word (4 * x.p.set a b + 2) = markW) :
    PRel { s with pair := s.pair.insert (x.p.set a b) (some ⟨(a, b), e, r, if ph then s.pnum + 1 else 0, s.pnum⟩,
      some (Way.mark 0)) } { x with p := keepMark x.p a b (valW r t x.h.num) } := by
  have ha' : a < 2 ^ 32 := Nat.lt_of_lt_of_le ha (by decide)
  have hj := PairImg.set_lt x.p a b
  have hl := mp_hl hr.ok.pair a b
  have hk0 := mp_key_ne ha1 ha' hb
  have hkm := mp_key_ne_mark ha hb
  have ht4 : t < 4 := by rw [ht]; unfold pairTag; have := Bool.toNat_le e; split <;> omega
  have hrb := Bool.toNat_le r
  have hword := fun i => PairImg.word_keepMark x.p a b (valW r t x.h.num) i hl
  have hlt := hr.ok.rel.num_lt
  have hv : (valW r t x.h.num).toNat = r.toNat + 2 ^ 8 * t + 2 ^ 32 * x.h.num := ConLecheX86.F2.Prove.Kept.PairHome.valW_toNat r (by omega) hlt
  have hlow1 := hr.ok.ways (2 * x.p.set a b + 1) (by omega)
  rw [show 2 * (2 * x.p.set a b + 1) + 1 = 4 * x.p.set a b + 3 by omega] at hlow1
  have h0n := numW_toNat (x.p.word (4 * x.p.set a b + 3)) (n := 0) (by decide)
  refine ⟨⟨?_, hr.ok.rel, ?_⟩, hr.lg, ?_, ?_, ?_, hr.num, hr.map, hr.at2⟩
  · exact ⟨hr.ok.pair.lg_le, by show (List.set _ _ _).length = _; simp only [List.length_set]; exact hr.ok.pair.len,
      by show _ + 8 * (List.set _ _ _).length < _; simp only [List.length_set]; exact hr.ok.pair.wrap⟩
  · intro o ho
    replace ho : o < 2 * x.p.n := ho
    show LowOK ((keepMark x.p a b (valW r t x.h.num)).word (2 * o + 1))
    rw [hword]
    by_cases h1 : 2 * o + 1 = 4 * x.p.set a b + 1
    · rw [ite_eq_left h1]; exact ⟨r, t, ht4, by rw [hv]; omega⟩
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      by_cases h3 : 2 * o + 1 = 4 * x.p.set a b + 3
      · rw [ite_eq_left h3]
        obtain ⟨r0, t0, h4, h5⟩ := hlow1
        exact ⟨r0, t0, h4, by rw [h0n]; omega⟩
      · rw [ite_eq_right h3]; exact hr.ok.ways o ho
  · intro j' hj'
    replace hj' : j' < x.p.n := hj'
    show (s.pair.insert _ _)[j']? = (keepMark x.p a b (valW r t x.h.num)).decSet j'
    rw [Std.HashMap.getElem?_insert]
    by_cases hjj : j' = x.p.set a b
    · have w0 := hword (4 * x.p.set a b)
      rw [ite_eq_right (by omega), ite_eq_left rfl] at w0
      have w1 := hword (4 * x.p.set a b + 1)
      rw [ite_eq_left rfl] at w1
      have w2 := hword (4 * x.p.set a b + 2)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hm] at w2
      have w3 := hword (4 * x.p.set a b + 3)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at w3
      rw [hjj, ite_eq_left (beq_self_eq_true _), PairImg.decSet_def, w0, w1, w2, w3,
        ite_eq_right (show ¬ (PairImg.key a b = 0#64 ∧ markW = 0#64) from fun h => hk0 h.1), PairImg.wayOf_def (PairImg.key a b),
        ite_eq_right hk0, ite_eq_right hkm, PairImg.wayOf_def markW, ite_eq_right (show ¬ markW = 0#64 by decide), ite_eq_left (show markW = markW from rfl),
        show hi32 (numW (x.p.word (4 * x.p.set a b + 3)) 0) = 0 by rw [mp_hi32, h0n]; omega]
      have hk := (mp_key_iff ha' hb (PairImg.key a b)).1 rfl
      have he := Bool.toNat_le e
      have f8 : X86WP.Heap.fld (valW r t x.h.num).toNat 8 1 = e.toNat := by
        rw [hv, ht, X86WP.Heap.fld_def]; unfold pairTag; split <;> omega
      have f9 : X86WP.Heap.fld (valW r t x.h.num).toNat 9 1 = if ph then 1 else 0 := by
        rw [hv, ht, X86WP.Heap.fld_def]; unfold pairTag; cases ph <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have f0 : X86WP.Heap.fld (valW r t x.h.num).toNat 0 8 = r.toNat := by rw [hv, X86WP.Heap.fld_def]; omega
      have fh : hi32 (valW r t x.h.num) = s.pnum := by rw [mp_hi32, hv, ← hr.num]; omega
      rw [f8, f9, f0, fh, hk.1, hk.2]
      cases ph <;> cases e <;> cases r <;> rfl
    · rw [ite_eq_right (by simp only [beq_iff_eq]; exact Ne.symm hjj), hr.sets _ hj', PairImg.decSet_def, PairImg.decSet_def]
      have hne : ∀ i, 4 * j' ≤ i → i < 4 * j' + 4 → (keepMark x.p a b (valW r t x.h.num)).word i = x.p.word i :=
        fun i h1 h2 => by rw [hword, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega)]
  · intro j' hj'
    replace hj' : x.p.n ≤ j' := hj'
    show (s.pair.insert _ _)[j']? = none
    rw [Std.HashMap.getElem?_insert, ite_eq_right (by simp only [beq_iff_eq]; omega)]
    exact hr.big j' hj'
  · intro o ho
    replace ho : o < 2 * x.p.n := ho
    show (keepMark x.p a b (valW r t x.h.num)).word (2 * o) = 0#64 →
      (keepMark x.p a b (valW r t x.h.num)).word (2 * o + 1) = 0#64
    rw [hword, hword]
    by_cases h0 : 2 * o = 4 * x.p.set a b
    · rw [ite_eq_right (by omega), ite_eq_left h0]; intro h; exact absurd h hk0
    · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right (by omega)]
      by_cases h2 : 2 * o = 4 * x.p.set a b + 2
      · rw [h2, hm]; intro h; exact absurd h (by decide)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hr.zero o ho

/-- **Behind a put the table stands for the model's**: `t` is the tag, the tower and 2 more for an entry of the present phase. -/
private theorem PRel.put {s : RState} {x x' : Two} (hr : PRel s x) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool) {t : Nat}
    (ht : t = pairTag e ph) (hp : PutPost x ((a, b), t) r x') : PRel (s.putWay e ph (a, b) r) x' := by
  unfold PutPost at hp
  dsimp only [Two.at] at hp
  by_cases hn : stamp (x.p.word (4 * x.p.set a b + 3)) = x.h.num
  ·
    rw [ite_eq_left hn, ite_eq_left (show x.h.room < 2 by have h1 := hr.ok.rel.room; have h2 : hBound = 0 := rfl; omega)] at hp
    subst hp
    obtain ⟨hz2, w, hw, hk, hput⟩ := mp_tight hr ha hb e ph r hn
    rw [hput]
    unfold RState.putTight
    by_cases hm : x.p.word (4 * x.p.set a b + 2) = markW
    · rw [ite_eq_left hm, ite_eq_left (show (w.key == markKey) = true from beq_iff_eq.mpr (hk.mpr hm))]
      exact hr.kept ha1 ha hb e ph r ht hm
    · rw [ite_eq_right hm, ite_eq_right (show ¬ (w.key == markKey) = true from fun h => hm (hk.mp (beq_iff_eq.mp h)))]
      exact hr.shifted ha1 ha hb e ph r ht
  ·
    rw [ite_eq_right hn] at hp
    subst hp
    rw [mp_shift hr ha hb e ph r hn]
    exact hr.shifted ha1 ha hb e ph r ht

/-! ## The laws of the relation -/

section
variable {s : RState} {p : PairImg} {h : HImg}

/-- **The look for a lasting entry answers the model's probe**: the sets, then the second home. -/
theorem PairRel.get (hr : PairRel s p h) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e : Bool) :
    bdec ((⟨p, h, s.second⟩ : Two).get e a b) = (s.getB e (a, b)).or (s.getF e false (a, b)) := hr.two.get ha1 ha hb e

theorem PairRel.get_le (hr : PairRel s p h) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e : Bool) :
    (⟨p, h, s.second⟩ : Two).get e a b ≤ 2 := hr.two.get_le ha1 ha hb e

/-- **The look for a phase entry answers the model's.** -/
theorem PairRel.getP (hr : PairRel s p h) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e : Bool) :
    bdec ((⟨p, h, s.second⟩ : Two).getP e a b) = s.getP e (a, b) := hr.two.getP ha1 ha hb e

theorem PairRel.getP_le (hr : PairRel s p h) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e : Bool) :
    (⟨p, h, s.second⟩ : Two).getP e a b ≤ 2 := hr.two.getP_le ha1 ha hb e

/-- **Behind a put the table stands for the model's**: `t` is the tag, the tower and 2 more for an entry of the present phase. -/
theorem PairRel.put (hr : PairRel s p h) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32 - 1) (hb : b < 2 ^ 32) (e ph r : Bool) {t : Nat} {x' : Two}
    (ht : t = pairTag e ph) (hp : PutPost ⟨p, h, s.second⟩ ((a, b), t) r x') :
    PairRel (s.putWay e ph (a, b) r) x'.p x'.h ∧ x'.m = (s.putWay e ph (a, b) r).second :=
  have h1 := hr.two.put ha1 ha hb e ph r ht hp
  ⟨h1.one, h1.map⟩

/-! ## The number goes up -/

/-- The second home with the number one higher: it is empty. -/
def riseH (h : HImg) : HImg := { h with num := h.num + 1, room := hBound }

/-- **The number goes up by one and the second home is empty.** -/
theorem PairRel.rise {s' : RState} (hr : PairRel s p h) (hp : s'.pair = s.pair) (hl : s'.pairLog = s.pairLog) (hn : s'.pnum = s.pnum + 1)
    (h2 : s'.second = ∅) (hat : s'.pair2At ≤ s'.pnum) (hlt : h.num + 1 < 2 ^ 32) : PairRel s' p (riseH h) :=
  ⟨⟨hr.ok.pair, by show HRel (riseH h) s'.second; rw [h2]; exact hr.ok.rel.rise hlt, hr.ok.ways⟩, by rw [hl]; exact hr.lg, fun j hj => by rw [hp]; exact hr.sets j hj,
    fun j hj => by rw [hp]; exact hr.big j hj, hr.zero, by rw [hn, ← hr.num]; rfl, hat⟩

/-- **A record is over.** -/
theorem PairRel.riseP (hr : PairRel s p h) (hlt : h.num + 1 < 2 ^ 32) : PairRel s.riseP p (riseH h) :=
  hr.rise rfl rfl rfl (by unfold RState.second RState.riseP; dsimp only; split <;> rfl) (Nat.le_succ_of_le hr.at2) hlt

/-- **A step of the overlay's generation is a step of the number.** -/
theorem PairRel.bump (hr : PairRel s p h) (hlt : h.num + 1 < 2 ^ 32) : PairRel { s with lgen := s.lgen + 1 } p (riseH h) := by
  have hn : ({ s with lgen := s.lgen + 1 } : RState).pnum = s.pnum + 1 := Nat.add_right_comm _ _ _
  refine hr.rise rfl rfl hn ?_ (by rw [hn]; exact Nat.le_succ_of_le hr.at2) hlt
  unfold RState.second
  rw [hn]
  exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hr.at2))

/-! ## The other writes -/

/-- **The relation reads the pairs' table and the generation alone.** -/
theorem PairRel.congr {s' : RState} (hr : PairRel s p h) (hp : s'.pairTab = s.pairTab) (hg : s'.lgen = s.lgen) (hl : s'.pairLog = s.pairLog) : PairRel s' p h := by
  have h1 : s'.pair = s.pair := congrArg Prod.fst hp
  have h2 : s'.pup = s.pup := congrArg (fun p => p.2.1) hp
  have h3 : s'.pair2 = s.pair2 := congrArg (fun p => p.2.2.1) hp
  have h4 : s'.pair2At = s.pair2At := congrArg (fun p => p.2.2.2) hp
  have hn : s'.pnum = s.pnum := by unfold RState.pnum; rw [hg, h2]
  have h5 : s'.second = s.second := by unfold RState.second; rw [hn, h3, h4]
  exact ⟨by rw [h5]; exact hr.ok, by rw [hl]; exact hr.lg, fun j hj => by rw [h1]; exact hr.sets j hj, fun j hj => by rw [h1]; exact hr.big j hj, hr.zero,
    by rw [hn]; exact hr.num, by rw [hn, h4]; exact hr.at2⟩

private theorem mp_xPut_pair (s : RState) (k : Handle) (f : XRec → XRec) :
    (s.xPut k f).pairTab = s.pairTab ∧ (s.xPut k f).lgen = s.lgen ∧ (s.xPut k f).pairLog = s.pairLog := by
  cases h : s.xrec[k]? with
  | some x => rw [M.xPut_some h]; exact ⟨rfl, rfl, rfl⟩
  | none => rw [M.xPut_none h]; split <;> exact ⟨rfl, rfl, rfl⟩

/-- A write of an X-record leaves the PAIR. -/
theorem PairRel.xPut (hr : PairRel s p h) (k : Handle) (f : XRec → XRec) : PairRel (s.xPut k f) p h :=
  have h := mp_xPut_pair s k f
  hr.congr h.1 h.2.1 h.2.2

/-- A unary write leaves the PAIR. -/
theorem PairRel.putURaw (hr : PairRel s p h) (e : Bool) (sl : Slot) (k v : Handle) : PairRel (s.putURaw e sl k v) p h := by
  cases e <;> cases sl
  · exact hr.congr rfl rfl rfl
  · exact hr
  · rw [M.putURaw_ff_whnf]; exact hr.xPut _ _
  · exact hr.congr rfl rfl rfl
  · rw [M.putURaw_ff_inferIO]; exact hr.xPut _ _
  · rw [M.putURaw_tt_whnfCore]; exact hr.xPut _ _
  · exact hr
  · rw [M.putURaw_tt_whnf]; exact hr.xPut _ _
  · rw [M.putURaw_tt_infer]; exact hr.xPut _ _
  · rw [M.putURaw_tt_inferIO]; exact hr.xPut _ _

theorem PairRel.store (hr : PairRel s p h) (st : Store) : PairRel { s with store := st } p h := hr.congr rfl rfl rfl

/-- A T15 write (`putLRaw`, the phase memo) leaves the PAIR. -/
theorem PairRel.putLRaw (hr : PairRel s p h) (sid : Nat) (k v : Handle) : PairRel (s.putLRaw sid k v) p h := hr.congr rfl rfl rfl

end

end ConLecheX86.Prove.Kept
