import ConLecheX86.F2.Prove.Lvl.FlatFrame

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

/-! ## Numbers -/

/-- The largest offset, as the machine takes it. -/
theorem max_word {a b : BitVec 64} {c s : Nat} (ha : a.toNat = c) (hb : b.toNat = s) (hc : c ≤ 600) (hs : s ≤ 600) :
    (BitVec.setWidth 64 (if (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) then BitVec.setWidth 32 b else BitVec.setWidth 32 a)).toNat = max c s := by
  have h1 : (BitVec.setWidth 32 a).toNat = c := by rw [BitVec.toNat_setWidth, ha]; omega
  have h2 : (BitVec.setWidth 32 b).toNat = s := by rw [BitVec.toNat_setWidth, hb]; omega
  rw [BitVec.toNat_setWidth]
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h1, h2] at h; omega
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h1, h2] at h; omega

theorem low32 {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n ≤ 600) : (BitVec.setWidth 32 b).toNat = n := by
  rw [BitVec.toNat_setWidth, h]; omega

/-- No step is left. -/
theorem step_none {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n ≤ 600) (hc : (BitVec.setWidth 32 b).ult 1#32 = true) : n = 0 := by
  simp only [BitVec.ult, decide_eq_true_eq, low32 h hn, BitVec.toNat_ofNat] at hc; omega

/-- A step is left. -/
theorem step_some {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n ≤ 600) (hc : (BitVec.setWidth 32 b).ult 1#32 = false) : ∃ n', n = n' + 1 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, low32 h hn, BitVec.toNat_ofNat] at hc
  exact ⟨n - 1, by omega⟩

theorem step_word {b : BitVec 64} {n n' : Nat} (h : b.toNat = n) (hn : n ≤ 600) (e : n = n' + 1) : (BitVec.setWidth 64 (BitVec.setWidth 32 b - 1#32)).toNat = n' := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, h]; omega

theorem succ_word {b : BitVec 64} {n : Nat} (h : b.toNat = n) (hn : n ≤ 600) : (BitVec.setWidth 64 (BitVec.setWidth 32 b + 1#32)).toNat = n + 1 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h]; omega

theorem off_le {b : BitVec 32} {n : Nat} (h : b.toNat = n) (hc : (7#32).ult b = false) : n < 8 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, h, BitVec.toNat_ofNat] at hc; omega

theorem off_gt {b : BitVec 32} {n : Nat} (h : b.toNat = n) (hc : (7#32).ult b = true) : 7 < n := by
  simp only [BitVec.ult, decide_eq_true_eq, h, BitVec.toNat_ofNat] at hc; omega

/-- The first place at which a parameter is looked up. -/
theorem first_place (b : BitVec 64) : ((b * 11400714819323198485#64) >>> 58).toNat = place b.toNat 0 := by
  unfold place start
  rw [Nat.add_zero, Nat.mod_eq_of_lt (a := _ / 2 ^ 58) (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rfl

/-- The stack's next entry. -/
theorem push_at {r sp : BitVec 64} {n : Nat} (h : r = sp + 392#64 + BitVec.ofNat 64 (8 * n)) : r + 8#64 = sp + 392#64 + BitVec.ofNat 64 (8 * (n + 1)) := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem push_words {r sp : BitVec 64} {n : Nat} (h : r = sp + 392#64 + BitVec.ofNat 64 (8 * n)) : r = sp + 392#64 + BitVec.ofNat 64 (4 * (2 * n)) := by
  rw [h]; congr 2; omega

theorem push_wr [XHost] {r sp : BitVec 64} {n : Nat} (h : r = sp + 392#64 + BitVec.ofNat 64 (8 * n)) (hn : n < 600) (hW : WrOK sp 5232) : WrOK r 4 ∧ WrOK (r + 4#64) 4 := by
  have h0 : (r - sp).toNat = 392 + 8 * n := by rw [h]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨hW.within (by omega), hW.within ?_⟩
  rw [show r + 4#64 - sp = (r - sp) + 4#64 by bv_omega, BitVec.toNat_add, h0]
  simp only [BitVec.toNat_ofNat]; omega

/-- A walk that stops leaves the answer 0. -/
theorem code_none {x : Args} {o : G} {r : Option (List (Option Name × Nat) × List Name)} (h : Run x o r) (hr : r = none) : (0#64 : BitVec 64) = BitVec.ofNat 64 (flatCode x.l x.m) := by
  subst hr; rw [h.stop]

theorem pop_at {r sp : BitVec 64} {n : Nat} (h : r = sp + 392#64 + BitVec.ofNat 64 (8 * (n + 1))) : r - 8#64 = sp + 392#64 + BitVec.ofNat 64 (8 * n) := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem pop_ne {r sp b : BitVec 64} {n : Nat} (h : r = sp + 392#64 + BitVec.ofNat 64 (8 * (n + 1))) (hb : b = sp + 392#64) (hn : n < 600) : r ≠ b := by
  rw [h, hb]; intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega

/-- The end's first round: the larger offset, at most 7. -/
theorem top_word {cl : BitVec 32} {b : BitVec 64} {c : Nat} (h : b.toNat = c) (hc : c ≤ 600) :
    (BitVec.setWidth 64 (if (7#32).ult (if (BitVec.setWidth 32 b).ult cl = true then cl else BitVec.setWidth 32 b) = true then 7#32
      else if (BitVec.setWidth 32 b).ult cl = true then cl else BitVec.setWidth 32 b)).toNat = min 7 (max cl.toNat c) := by
  have h1 := low32 h hc
  have h2 : (if (BitVec.setWidth 32 b).ult cl = true then cl else BitVec.setWidth 32 b).toNat = max cl.toNat c := by
    split
    · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h1] at h; omega
    · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h1] at h; omega
  revert h2
  generalize (if (BitVec.setWidth 32 b).ult cl = true then cl else BitVec.setWidth 32 b) = w
  intro h2
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h2, BitVec.toNat_ofNat] at h ⊢; omega
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, h2, BitVec.toNat_ofNat] at h ⊢; omega

/-- The shift count of a place. -/
theorem shift_place {b : BitVec 64} {i : Nat} (h : b.toNat = i) (hi : i < 64) : (BitVec.extractLsb' 0 8 b).toNat &&& 63 = i := by
  rw [BitVec.extractLsb'_toNat, h, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_zero]; omega

theorem bit_zero {g : BitVec 64} {i : Nat} (hi : i < 64) : g &&& 1#64 <<< i = 0#64 ↔ g.getLsbD i = false := by
  constructor
  · intro h
    have := congrArg (·.getLsbD i) h
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases hji : j = i
    · subst hji; simp [h]
    · by_cases h1 : j < i
      · simp [h1]
      · have : j - i ≠ 0 := by omega
        simp [BitVec.getLsbD_one, this]

/-- The next place. -/
theorem next_place {b : BitVec 64} {h d : Nat} (hb : b.toNat = place h d) : (BitVec.setWidth 64 ((BitVec.setWidth 32 b + 1#32) &&& 63#32)).toNat = place h (d + 1) := by
  have h1 := place_lt h d
  have h2 : (BitVec.setWidth 32 b + 1#32).toNat = place h d + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hb]; omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, h2, show (63#32 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold place at h1 ⊢; omega

theorem tab_at {sp c : BitVec 64} {i : Nat} (h : c.toNat = i) (hi : i < 64) : sp + c * 4#64 + 8#64 = sp + 8#64 + BitVec.ofNat 64 (4 * i) ∧ (sp + c * 4#64 + 8#64 - sp).toNat = 8 + 4 * i := by
  constructor
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega

theorem set_at {sp r c : BitVec 64} {i q : Nat} (h : c.toNat = i) (hi : i < 8) (hr : r = sp + BitVec.ofNat 64 q) (hq : q ≤ 328) :
    r + c * 8#64 = sp + BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * i) ∧ (r + c * 8#64 - sp).toNat = q + 8 * i := by
  subst hr
  constructor
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega

/-- The model's step at a parameter. -/
theorem walk_param {y : Name} {n m : Nat} {S : List (Level × Nat)} {N : List (Option Name × Nat)} {P : List Name} (hn : n < 8) :
    walk ((.param y, n) :: S) m N P = if y ∈ P then walk S m ((some y, n) :: N) P else if 63 ≤ P.length then none else walk S m ((some y, n) :: N) (y :: P) := by
  rw [walk, ite_eq_right (by omega)]

theorem wide32 (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide))

end ConLecheX86.F2.Prove.Lvl.Flat
