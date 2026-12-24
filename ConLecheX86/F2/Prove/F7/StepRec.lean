import ConLecheX86.F2.Prove.F7.StepBase2
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

/-- A CREC whose kind byte is 2 is a definition; its hint is read from c0 and c3. -/
theorem ha_kind_defn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : Env.KindAt ws lim o c)
    (h2 : fld (ws.getD o 0) 0 8 = 2) :
    ∃ cv val hint, c = .defnInfo cv val hint ∧ Env.HintAt (ws.getD o 0) (ws.getD (o + 3) 0) hint := by
  cases c with
  | defnInfo cv val hint => exact ⟨cv, val, hint, rfl, h.2.2⟩
  | axiomInfo _ => simp only [Env.KindAt] at h; lia
  | thmInfo _ => simp only [Env.KindAt] at h; lia
  | indInfo _ _ => simp only [Env.KindAt] at h; lia
  | ctorInfo _ _ _ _ => simp only [Env.KindAt] at h; lia
  | recInfo _ _ _ _ _ => simp only [Env.KindAt] at h; lia

/-- A CREC whose kind byte is not 2 is not a definition. -/
theorem ha_kind_ndefn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : Env.KindAt ws lim o c)
    (h2 : fld (ws.getD o 0) 0 8 ≠ 2) : ∀ cv val hint, c ≠ .defnInfo cv val hint := by
  rintro cv val hint rfl
  exact h2 h.1

theorem ha_fld_lt (w : BitVec 64) (k n : Nat) : fld w k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

/-- What a definition's record says to the step. -/
structure DefnRec (ws : List (BitVec 64)) (o : Nat) (cv : CValH) (hint : ReducibilityHint) (p : Nat) : Prop where
  code : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 8 8 = hcode hint
  height : hcode hint = 2 → (ws.getD (o + 3) 0#64).toNat = hht hint
  bound : hht hint < 2 ^ 64
  list : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 = p
  list_lt : p < 2 ^ 32
  list_in : p + 1 ≤ ws.length
  count : ConLecheX86.Prove.Store.fld (ws.getD p 0#64) 0 32 = cv.lps.length
  count_lt : cv.lps.length < 2 ^ 32

/-- **A record whose kind byte is 2 is a definition's**, with the hint, the height and the level parameters the step reads. -/
theorem rec_defn {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : ConLecheX86.Prove.Env.CRecOK ws lim o c) (hlim : lim ≤ ws.length)
    (h2 : ConLecheX86.Prove.Store.fld (ws.getD o 0#64) 0 8 = 2) :
    ∃ cv val hint p, c = .defnInfo cv val hint ∧ DefnRec ws o cv hint p := by
  obtain ⟨h6, -, hl, -, hk⟩ := h
  obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hk h2
  obtain ⟨p, hp⟩ : ∃ p, ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
  rw [hp] at hl
  have hpl : p + 1 ≤ ws.length := by have := hl.1; simp only [ConLecheX86.Prove.Env.listWords] at this; lia
  have hcnt : ConLecheX86.Prove.Store.fld (ws.getD p 0#64) 0 32 = cv.lps.length := by
    have := hl.2.1
    simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
    exact this
  refine ⟨cv, val, hint, p, rfl, ?_, ?_, ?_, hp, by rw [← hp]; exact ha_fld_lt _ 32 32, hpl, hcnt, by rw [← hcnt]; exact ha_fld_lt _ 0 32⟩
  · cases hint <;> simp only [ConLecheX86.Prove.Env.HintAt] at hH
    · exact hH
    · exact hH
    · exact hH.1
  · intro hc
    cases hint <;> simp only [ConLecheX86.Prove.Env.HintAt, hcode] at hH hc
    · lia
    · lia
    · exact hH.2
  · cases hint <;> simp only [ConLecheX86.Prove.Env.HintAt] at hH
    · show 0 < 2 ^ 64; decide
    · show 0 < 2 ^ 64; decide
    · rw [← hH.2]; exact BitVec.isLt _

/-- The kind byte in the 16-bit load. -/
theorem kh8 (w : BitVec 64) : BitVec.setWidth 8 (BitVec.setWidth 16 w) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld w 0 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
  lia

/-- The 16-bit load of a definition's kind and hint bytes. -/
theorem kh16 {w : BitVec 64} {c : Nat} (h2 : ConLecheX86.Prove.Store.fld w 0 8 = 2) (hc : ConLecheX86.Prove.Store.fld w 8 8 = c) :
    (BitVec.setWidth 16 w).toNat = 2 + 256 * c := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h2 hc
  simp only [BitVec.toNat_setWidth]
  lia

/-- The two bytes as a 32-bit value. -/
theorem kh32 {w : BitVec 64} {c : Nat} (h2 : ConLecheX86.Prove.Store.fld w 0 8 = 2) (hc : ConLecheX86.Prove.Store.fld w 8 8 = c) :
    BitVec.setWidth 32 (BitVec.setWidth 16 w) = BitVec.ofNat 32 (2 + 256 * c) := by
  apply BitVec.eq_of_toNat_eq
  have h := kh16 h2 hc
  have hl := (BitVec.setWidth 16 w).isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]

/-- The lower half of a slot after a 32-bit store into it. -/
theorem put32 (x : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (X86WP.Heap.putW x 0 .W32 v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, X86WP.Heap.toNat_putW x 0 .W32 v (by decide)]
  have hv := v.isLt
  show (x.toNat % 2 ^ (8 * 0) + v.toNat * 2 ^ (8 * 0) + x.toNat / 2 ^ (8 * (0 + 4)) * 2 ^ (8 * (0 + 4))) % 2 ^ 32 = v.toNat
  lia

/-- Two stores into the eight slots, read back slot by slot (so that no later step compares the two lists themselves). -/
theorem two_sets {l : List (BitVec 64)} {i j : Nat} {a b : BitVec 64} (hl : l.length = 8) (hi : i < 8) (hj : j < 8) (hij : i ≠ j) :
    ((l.set i a).set j b).length = 8 ∧ ((l.set i a).set j b).getD i 0#64 = a ∧ ((l.set i a).set j b).getD j 0#64 = b ∧
      ∀ k, k ≠ i → k ≠ j → ((l.set i a).set j b).getD k 0#64 = l.getD k 0#64 := by
  refine ⟨by rw [List.length_set, List.length_set, hl], ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij), List.getElem?_set_self (by rw [hl]; exact hi)]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_set, hl]; exact hj)]; rfl
  · intro k h1 h2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]

/-- The word index of a scaled address. -/
theorem idx8 {r : BitVec 64} {o : Nat} (hr : r.toNat = o) (ho : o < 2 ^ 32) : (r * 8#64).toNat / 8 = o := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hr]; lia

/-- The place of a record of ENV. -/
theorem place_of_env {e : ConLecheX86.Prove.Env.EnvImg} {u o h : Nat} (hu : u = o) (ho : o + 6 ≤ e.ews.length)
    (hh : (e.ews.getD (o + 3) 0#64).toNat = h) {w : BitVec 64} (hw : w = BitVec.ofNat 64 u) : HtAt e w h :=
  .inl ⟨o, by lia, hu ▸ hw, hh⟩

theorem rec_of_env {e : ConLecheX86.Prove.Env.EnvImg} {u o : Nat} {P : List (BitVec 64) → Nat → Prop} (hu : u = o) (ho : o + 6 ≤ e.ews.length)
    (hh : P e.ews o) {w : BitVec 64} (hw : w = BitVec.ofNat 64 u) : RecAt e w P :=
  .inl ⟨o, by lia, hu ▸ hw, hh⟩

/-- An arithmetic shift by 3 and a multiplication by 8 give a multiple of 8 back. -/
theorem sar3_mul8 {x : BitVec 64} (h : x.toNat % 8 = 0) : x.sshiftRight 3 * 8#64 = x := by
  have e : ∀ y : BitVec 64, y * 8#64 = y <<< 3 := fun y => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [e]
  have h3 : ∀ i, i < 3 → x.getLsbD i = false := by
    intro i hi
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have : i = 0 ∨ i = 1 ∨ i = 2 := by lia
    rcases this with rfl | rfl | rfl <;> simp only [decide_eq_false_iff_not] <;> lia
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h' : i < 3
  · rw [h3 i h']; simp [h']
  · rw [BitVec.getLsbD_sshiftRight, show 3 + (i - 3) = i by lia]
    simp [hi, h', show ¬ (64 ≤ i - 3) by lia]

/-- The place of a record of the overlay's area, as the text makes it. -/
theorem place_of_ovl {e : ConLecheX86.Prove.Env.EnvImg} {o h : Nat} (hal : (e.rb - e.eb).toNat % 8 = 0) (ho : o + 6 ≤ e.rws.length)
    (hh : (e.rws.getD (o + 3) 0#64).toNat = h) :
    HtAt e ((e.rb + BitVec.ofNat 64 (8 * o) - e.eb).sshiftRight 3) h := by
  refine .inr ⟨o, by lia, ?_, hh⟩
  rw [sar3_mul8]
  · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have : (e.rb + BitVec.ofNat 64 (8 * o) - e.eb).toNat = ((e.rb - e.eb).toNat + 8 * o) % 2 ^ 64 := by
      rw [show e.rb + BitVec.ofNat 64 (8 * o) - e.eb = (e.rb - e.eb) + BitVec.ofNat 64 (8 * o) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    lia

theorem place_of_env_sar {e : ConLecheX86.Prove.Env.EnvImg} {o h : Nat} (hc : o < 2 ^ 32) (ho : o + 6 ≤ e.ews.length)
    (hh : (e.ews.getD (o + 3) 0#64).toNat = h) :
    HtAt e ((BitVec.ofNat 64 (8 * o)).sshiftRight 3) h := by
  refine .inl ⟨o, by lia, ?_, hh⟩
  apply BitVec.eq_of_toNat_eq
  have hm : (BitVec.ofNat 64 (8 * o)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; simp; lia
  rw [BitVec.toNat_sshiftRight_of_msb_false hm]
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

theorem rec_of_ovl {e : ConLecheX86.Prove.Env.EnvImg} {o : Nat} {P : List (BitVec 64) → Nat → Prop} (hal : (e.rb - e.eb).toNat % 8 = 0) (ho : o + 6 ≤ e.rws.length)
    (hh : P e.rws o) :
    RecAt e ((e.rb + BitVec.ofNat 64 (8 * o) - e.eb).sshiftRight 3) P := by
  refine .inr ⟨o, by lia, ?_, hh⟩
  rw [sar3_mul8]
  · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have : (e.rb + BitVec.ofNat 64 (8 * o) - e.eb).toNat = ((e.rb - e.eb).toNat + 8 * o) % 2 ^ 64 := by
      rw [show e.rb + BitVec.ofNat 64 (8 * o) - e.eb = (e.rb - e.eb) + BitVec.ofNat 64 (8 * o) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    lia

theorem rec_of_env_sar {e : ConLecheX86.Prove.Env.EnvImg} {o : Nat} {P : List (BitVec 64) → Nat → Prop} (hc : o < 2 ^ 32) (ho : o + 6 ≤ e.ews.length)
    (hh : P e.ews o) :
    RecAt e ((BitVec.ofNat 64 (8 * o)).sshiftRight 3) P := by
  refine .inl ⟨o, by lia, ?_, hh⟩
  apply BitVec.eq_of_toNat_eq
  have hm : (BitVec.ofNat 64 (8 * o)).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; simp; lia
  rw [BitVec.toNat_sshiftRight_of_msb_false hm]
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

/-- The value word of a definition's record. -/
theorem defn_val {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {val : Handle} {hint : ReducibilityHint}
    (h : ConLecheX86.Prove.Env.CRecOK ws lim o (.defnInfo cv val hint)) : ConLecheX86.Prove.Store.fld (ws.getD (o + 2) 0#64) 32 32 = val :=
  h.2.2.2.2.2.1

/-- A side's slots read from another list with the same four words. -/
theorem slotsF_keep {V : KView} {env : V.Env} {sl sl' : List (BitVec 64)} {u : Bool} {hint : ReducibilityHint} {hd : Handle}
    (h0 : sl'.getD 0 0#64 = sl.getD 0 0#64) (h2 : sl'.getD 2 0#64 = sl.getD 2 0#64) (h3 : sl'.getD 3 0#64 = sl.getD 3 0#64)
    (h4 : sl'.getD 4 0#64 = sl.getD 4 0#64) (h : SlotsOf V env sl 0 u hint hd) : SlotsOf V env sl' 0 u hint hd := by
  obtain ⟨g0, g2, g3, g4⟩ := h
  exact ⟨h0.trans g0, h2.trans g2, fun hu => (congrArg (BitVec.setWidth 32) h3).trans (g3 hu), fun hu hc => by
    have g := g4 hu hc
    rw [show 4 + 3 * 0 = 4 from rfl] at g ⊢
    rw [h4]; exact g⟩

/-- The flag slot set: a definition with the right number of levels. -/
theorem flag_set {V : KView} {env : V.Env} {sl : List (BitVec 64)} {i : Nat} {hint : ReducibilityHint} {hd : Handle} (hl : sl.length = 8) (hi : i ≤ 1)
    (h0 : sl.getD i 0#64 = BitVec.ofNat 64 hd)
    (h3 : BitVec.setWidth 32 (sl.getD (3 + 3 * i) 0#64) = BitVec.ofNat 32 (2 + 256 * hcode hint))
    (h4 : hcode hint = 2 → PlaceAt V env (sl.getD (4 + 3 * i) 0#64) (hht hint)) :
    (sl.set (2 + 3 * i) 1#64).length = 8 ∧ SlotsOf V env (sl.set (2 + 3 * i) 1#64) i true hint hd := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hl
  have hi' : i = 0 ∨ i = 1 := by lia
  rcases hi' with rfl | rfl
  · exact ⟨rfl, slots_true h0 rfl h3 h4⟩
  · exact ⟨rfl, slots_true h0 rfl h3 h4⟩

/-- Side `b`'s flag leaves side `a`'s slots. -/
theorem flag_keep {V : KView} {env : V.Env} {sl : List (BitVec 64)} {ua : Bool} {hint : ReducibilityHint} {hd : Handle} (hl : sl.length = 8)
    (h : SlotsOf V env sl 0 ua hint hd) : SlotsOf V env (sl.set 5 1#64) 0 ua hint hd := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hl
  exact h

variable [XHost]

omit [XHost] in
/-- **The height word of a record at its place.** -/
theorem ht_read {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {h : Nat} (hp : HtAt e w h) {P F : SepProp}
    (hP : P ⊢ (e.eb ↦₆₄* e.ews) ∗ (e.rb ↦₆₄* e.rws) ∗ F) :
    MemRd (Satisfies P) (e.eb + w * 8#64 + 24#64) .W64 (BitVec.ofNat 64 h) := by
  rcases hp with ⟨o, ho, rfl, hh⟩ | ⟨o, ho, hw, hh⟩
  · have hr := MemRd.of_words64_word (w := .W64) (o := 0) (j := o + 3) hP (by decide) (by lia)
    have ha : e.eb + BitVec.ofNat 64 (8 * (o + 3)) + BitVec.ofNat 64 0 = e.eb + BitVec.ofNat 64 o * 8#64 + 24#64 := by
      have e1 : BitVec.ofNat 64 (8 * (o + 3)) = BitVec.ofNat 64 o * 8#64 + 24#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia
      rw [e1, BitVec.add_zero, BitVec.add_assoc]
    have hv : ((e.ews.getD (o + 3) 0#64 >>> (8 * 0)).setWidth Width.W64.bits) = BitVec.ofNat 64 h := by
      rw [← hh]
      apply BitVec.eq_of_toNat_eq
      show ((e.ews.getD (o + 3) 0#64 >>> 0).setWidth 64).toNat = _
      simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq, BitVec.ofNat_toNat]
    rw [ha, hv] at hr
    exact hr
  · have hP' : P ⊢ (e.rb ↦₆₄* e.rws) ∗ ((e.eb ↦₆₄* e.ews) ∗ F) := by
      refine SepProp.entails_trans hP ?_
      rw [sepConj_left_comm]; exact entails_refl _
    have hr := MemRd.of_words64_word (w := .W64) (o := 0) (j := o + 3) hP' (by decide) (by lia)
    have ha : e.rb + BitVec.ofNat 64 (8 * (o + 3)) + BitVec.ofNat 64 0 = e.eb + w * 8#64 + 24#64 := by
      rw [hw]
      have e1 : BitVec.ofNat 64 (8 * (o + 3)) = BitVec.ofNat 64 (8 * o) + 24#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia
      rw [e1, BitVec.add_zero, BitVec.add_assoc]
    have hv : ((e.rws.getD (o + 3) 0#64 >>> (8 * 0)).setWidth Width.W64.bits) = BitVec.ofNat 64 h := by
      rw [← hh]
      apply BitVec.eq_of_toNat_eq
      show ((e.rws.getD (o + 3) 0#64 >>> 0).setWidth 64).toNat = _
      simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq, BitVec.ofNat_toNat]
    rw [ha, hv] at hr
    exact hr

/-- The height word may be read. -/
theorem ht_acc {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {h : Nat} (hp : HtAt e w h)
    (hE : RdOK e.eb (8 * e.ews.length)) (hR : RdOK e.rb (8 * e.rws.length)) :
    RdOK (e.eb + w * 8#64 + 24#64) 8 := by
  rcases hp with ⟨o, ho, rfl, -⟩ | ⟨o, ho, hw, -⟩
  · refine hE.within ?_
    rw [show e.eb + BitVec.ofNat 64 o * 8#64 + 24#64 - e.eb = BitVec.ofNat 64 o * 8#64 + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia
  · rw [hw]
    refine hR.within ?_
    rw [show e.rb + BitVec.ofNat 64 (8 * o) + 24#64 - e.rb = BitVec.ofNat 64 (8 * o) + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia

omit [XHost] in
/-- **The value word of a record at its place**: the 32-bit load at offset 20. -/
theorem val_read {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {val : Handle}
    (hp : RecAt e w (fun ws o => ConLecheX86.Prove.Store.fld (ws.getD (o + 2) 0#64) 32 32 = val)) {P F : SepProp}
    (hP : P ⊢ (e.eb ↦₆₄* e.ews) ∗ (e.rb ↦₆₄* e.rws) ∗ F) :
    MemRd (Satisfies P) (e.eb + w * 8#64 + 20#64) .W32 (BitVec.ofNat 32 val) := by
  have hw32 : ∀ x : BitVec 64, ConLecheX86.Prove.Store.fld x 32 32 = val → (x >>> (8 * 4)).setWidth Width.W32.bits = BitVec.ofNat 32 val := by
    intro x hx
    apply BitVec.eq_of_toNat_eq
    rw [← hx]
    show ((x >>> 32).setWidth 32).toNat = (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld x 32 32)).toNat
    simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    lia
  rcases hp with ⟨o, ho, rfl, hh⟩ | ⟨o, ho, hw, hh⟩
  · have hr := MemRd.of_words64_word (w := .W32) (o := 4) (j := o + 2) hP (by decide) (by lia)
    have ha : e.eb + BitVec.ofNat 64 (8 * (o + 2)) + BitVec.ofNat 64 4 = e.eb + BitVec.ofNat 64 o * 8#64 + 20#64 := by
      have e1 : BitVec.ofNat 64 (8 * (o + 2)) + BitVec.ofNat 64 4 = BitVec.ofNat 64 o * 8#64 + 20#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia
      rw [BitVec.add_assoc, e1, ← BitVec.add_assoc]
    rw [ha, hw32 _ hh] at hr
    exact hr
  · have hP' : P ⊢ (e.rb ↦₆₄* e.rws) ∗ ((e.eb ↦₆₄* e.ews) ∗ F) := by
      refine SepProp.entails_trans hP ?_
      rw [sepConj_left_comm]; exact entails_refl _
    have hr := MemRd.of_words64_word (w := .W32) (o := 4) (j := o + 2) hP' (by decide) (by lia)
    have ha : e.rb + BitVec.ofNat 64 (8 * (o + 2)) + BitVec.ofNat 64 4 = e.eb + w * 8#64 + 20#64 := by
      rw [hw]
      have e1 : BitVec.ofNat 64 (8 * (o + 2)) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (8 * o) + 20#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia
      rw [BitVec.add_assoc, e1, ← BitVec.add_assoc]
    rw [ha, hw32 _ hh] at hr
    exact hr

/-- The value word may be read. -/
theorem val_acc {e : ConLecheX86.Prove.Env.EnvImg} {w : BitVec 64} {P : List (BitVec 64) → Nat → Prop} (hp : RecAt e w P)
    (hE : RdOK e.eb (8 * e.ews.length)) (hR : RdOK e.rb (8 * e.rws.length)) :
    RdOK (e.eb + w * 8#64 + 20#64) 4 := by
  rcases hp with ⟨o, ho, rfl, -⟩ | ⟨o, ho, hw, -⟩
  · refine hE.within ?_
    rw [show e.eb + BitVec.ofNat 64 o * 8#64 + 20#64 - e.eb = BitVec.ofNat 64 o * 8#64 + 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia
  · rw [hw]
    refine hR.within ?_
    rw [show e.rb + BitVec.ofNat 64 (8 * o) + 20#64 - e.rb = BitVec.ofNat 64 (8 * o) + 20#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia

omit [XHost] in
/-- The hint byte of a slot. -/
theorem kb8 {x : BitVec 64} {c : Nat} (h : BitVec.setWidth 32 x = BitVec.ofNat 32 (2 + 256 * c)) (hc : c ≤ 2) :
    BitVec.setWidth 8 (x >>> 8) = BitVec.ofNat 8 c := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
theorem ofNat8_iff {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) : BitVec.ofNat 8 a = BitVec.ofNat 8 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; lia
  · rintro rfl; rfl

omit [XHost] in
/-- The two sides' kind and hint bytes are the same exactly when the hint bytes are. -/
theorem kh_iff {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) :
    BitVec.ofNat 32 (2 + 256 * a) = BitVec.ofNat 32 (2 + 256 * b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; lia
  · rintro rfl; rfl

end ConLecheX86.F2.Prove.F7.Step
