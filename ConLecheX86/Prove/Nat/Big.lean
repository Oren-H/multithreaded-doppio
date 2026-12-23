import ConLecheX86.Prove.Nat.BigLend
import X86WP.Rules.Gap.Stack
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Node
open ConLecheX86.Pilot (AddResult natAddC)

set_option linter.unusedSectionVars false

/-! ## The cuts -/

variable [XHost]

/-- The registers of a cut after the entry: `rsp = rsp₀ - 40`, aligned; `r14`, `r15`, DF, the constants kept. -/
abbrev Fr (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The access facts of the frame from `r`: the 48 bytes up to the return cell, the call's cell and the room. -/
def FrameOK (dg : Nat) (r : BitVec 64) : Prop :=
  X86WP.WrOK r 48 ∧ X86WP.WrOK (r - 8#64 - BitVec.ofNat 64 dg) (dg + 8)

omit [XHost] in
/-- An owned word array around the slice of `k` words from word `i`. -/
theorem arena_split (B : BitVec 64) (ws : List (BitVec 64)) (i k : Nat) (h : i + k ≤ ws.length) :
    (B ↦₆₄* ws) = (B ↦₆₄* ws.take i) ∗ (((B + BitVec.ofNat 64 (8 * i)) ↦₆₄* (ws.drop i).take k) ∗
      ((B + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * k)) ↦₆₄* (ws.drop i).drop k)) := by
  conv => lhs; rw [← List.take_append_drop i ws, ← List.take_append_drop k (ws.drop i)]
  rw [WordArrays.pointsToWords64_append, WordArrays.pointsToWords64_append, List.length_take_of_le (by omega),
    List.length_take_of_le (by simp only [List.length_drop]; omega)]

omit [XHost] in
theorem peel (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  rw [memRegion_split_top (n := 8) (by omega) hd, show d + 8 - 8 = d by omega, ha]

omit [XHost] in
theorem slice_len {ws : List (BitVec 64)} {i k : Nat} (hik : i + k ≤ ws.length) :
    ((ws.drop i).take k).length = k := by
  simp only [List.length_take, List.length_drop]; omega

omit [XHost] in
theorem ite_cases {c : Prop} [Decidable c] {P Q : Prop} (h : if c then P else Q) : (c ∧ P) ∨ (¬c ∧ Q) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by rw [if_pos hc] at h; exact h⟩
  · exact Or.inr ⟨hc, by rw [if_neg hc] at h; exact h⟩

omit [XHost] in
theorem refused_of_size {op : ConLeche.Cached.NatBinOp} {v : Nat}
    (h : ConLeche.Cached.natSizeBytes v ≤ maxNat) :
    ConLeche.Cached.natResultRefused maxNat op (.lit (.natVal v)) = false := by
  cases op <;> simp only [ConLeche.Cached.natResultRefused] <;> exact decide_eq_false (by omega)

omit [XHost] in
theorem ordCode_lt3 (o : Ordering) : Limbs.ordCode o < 3 := by cases o <;> decide

omit [XHost] in
theorem ordCode_one {a b : Nat} : Limbs.ordCode (compare a b) = 1 ↔ a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Limbs.ordCode_lt h]; omega
  · rw [Limbs.ordCode_eq h]; omega
  · rw [Limbs.ordCode_gt h]; omega

omit [XHost] in
theorem ordCode_le1 {a b : Nat} : Limbs.ordCode (compare a b) ≤ 1 ↔ a ≤ b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Limbs.ordCode_lt h]; omega
  · rw [Limbs.ordCode_eq h]; omega
  · rw [Limbs.ordCode_gt h]; omega

omit [XHost] in
theorem grant_e (r0 : BitVec 64) (dg : Nat) (hd : dg + 48 < 2 ^ 64) :
    memRegion (r0 - 32#64 - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r0 - 40#64) 8 ∗ memRegion (r0 - 40#64 - 8#64) 8 ∗
        memRegion (r0 - 40#64 - 8#64 - BitVec.ofNat 64 dg) dg := by
  rw [X86WP.region_top_split (r := r0 - 32#64) (n := 8) (by omega) (by omega),
    show dg + 16 - 8 = dg + 8 by omega,
    X86WP.region_top_split (r := r0 - 32#64 - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show dg + 8 - 8 = dg by omega]
  have e1 : r0 - 32#64 - BitVec.ofNat 64 8 = r0 - 40#64 := by bv_omega
  have e2 : r0 - 32#64 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 = r0 - 40#64 - 8#64 := by bv_omega
  rw [e2, e1]

theorem frame_of_entry {r : BitVec 64} {dg : Nat} (hdg : dg + 48 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 48)) (dg + 56)) : FrameOK dg (r - 40#64) := by
  refine ⟨hW.within ?_, hW.within ?_⟩
  · rw [X86WP.sub_sub_sub_cancel]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have e : r - 40#64 - 8#64 - BitVec.ofNat 64 dg - (r - BitVec.ofNat 64 (dg + 48)) = 0#64 := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; bv_omega
    rw [e]; simp

omit [XHost] in
theorem opIdx_lt (o : ConLeche.Cached.NatBinOp) : opIdx o < 14 := by cases o <;> decide

omit [XHost] in
theorem opIdx_inj {a b : ConLeche.Cached.NatBinOp} (h : opIdx a = opIdx b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp only [opIdx] at h; omega)

omit [XHost] in
theorem ult2_false {v : BitVec 64} (h : v.ult 2#64 = false) : 2 ≤ v.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h; omega

omit [XHost] in
theorem ult2_true {v : BitVec 64} (h : v.ult 2#64 = true) : v.toNat < 2 := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h; omega

omit [XHost] in
theorem beq0_false {v : BitVec 64} (h : (v == 0#64) = false) : v.toNat ≠ 0 := by
  intro h0
  have : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
  simp [this] at h

omit [XHost] in
theorem eq0_toNat {v : BitVec 64} (h : v = 0#64) : v.toNat = 0 := by rw [h]; rfl

omit [XHost] in
/-- A shift by a canonical count of two or more words clears every number of at most `2^32` words. -/
theorem shr_big {l a : List (BitVec 64)} (hc : Canonical l) (hl : 2 ≤ l.length) (ha : a.length ≤ 2 ^ 32) :
    Nat.shiftRight (natOfWords a) (natOfWords l) = 0 := by
  have h1 := natOfWords_ge_of_canonical l hc (by intro h; simp [h] at hl)
  have h2 := natOfWords_lt a
  have h3 : 2 ^ 64 ≤ 2 ^ (64 * (l.length - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  show natOfWords a >>> natOfWords l = 0
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt
  calc natOfWords a < 2 ^ (64 * a.length) := h2
    _ ≤ 2 ^ (natOfWords l) := Nat.pow_le_pow_right (by omega) (by omega)

omit [XHost] in
theorem ult_false_le {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

omit [XHost] in
/-- A number on `k ≥ 1` words has at most `8 k` bytes in con-leche's measure. -/
theorem size_words {l : List (BitVec 64)} (hl : 1 ≤ l.length) :
    ConLeche.Cached.natSizeBytes (natOfWords l) ≤ 8 * l.length := by
  by_cases h0 : natOfWords l = 0
  · rw [h0]; simp only [ConLeche.Cached.natSizeBytes, Nat.log2_zero, Nat.zero_div]; omega
  have h1 := natOfWords_lt l
  have h2 := (Nat.log2_lt h0).2 h1
  unfold ConLeche.Cached.natSizeBytes
  have h3 : (natOfWords l).log2 / 64 < l.length := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact h2
  omega

omit [XHost] in
theorem shl_ok {a b : Nat} (hb : b ≤ 4294967295)
    (hs : ConLeche.Cached.natSizeBytes a + b / 8 + 1 ≤ 134217728) :
    ConLeche.Cached.natOpRefusal maxNat .shiftLeft a b = none := by
  simp only [ConLeche.Cached.natOpRefusal, maxNat, ConLeche.Cached.maxNatSizeDefault,
    ConLeche.Cached.natCountMax]
  simp [Nat.not_lt.mpr hb, Nat.not_lt.mpr hs]

omit [XHost] in
theorem setw_ne6 {v : BitVec 64} (h : (BitVec.setWidth 32 v == 6#32) = false) : v.toNat % 2 ^ 32 ≠ 6 := by
  intro h6
  have : BitVec.setWidth 32 v = 6#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h6]; rfl)
  simp [this] at h

omit [XHost] in
theorem ex3_intro {A B C : Type} {P : A → B → C → SepProp} {Q : SepProp} (a : A) (b : B) (c : C)
    (h : Q ⊢ P a b c) : Q ⊢ ∃∗ a, ∃∗ b, ∃∗ c, P a b c :=
  entails_trans h (entails_trans (sepExists_intro (P := fun c => P a b c) c)
    (entails_trans (sepExists_intro (P := fun b => ∃∗ c, P a b c) b)
      (sepExists_intro (P := fun a => ∃∗ b, ∃∗ c, P a b c) a)))

omit [XHost] in
theorem lsp_split (L : BitVec 64) (l : List (BitVec 64)) (m : Nat) (h : m ≤ l.length) :
    (L ↦₆₄* l) = (L ↦₆₄* l.take m) ∗ ((L + BitVec.ofNat 64 (8 * m)) ↦₆₄* l.drop m) := by
  conv => lhs; rw [← List.take_append_drop m l]
  rw [WordArrays.pointsToWords64_append, List.length_take_of_le h]

omit [XHost] in
theorem addr8 {L r : BitVec 64} {m : Nat} (h : r.toNat = m) : L + r * 8#64 = L + BitVec.ofNat 64 (8 * m) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]; omega

omit [XHost] in
theorem pow_ok {a b : Nat} (hb : b ≤ 4294967295) (hs : ConLeche.Cached.natSizeBytes a ≤ 134217728 / b) :
    ConLeche.Cached.natOpRefusal maxNat .pow a b = none := by
  simp only [ConLeche.Cached.natOpRefusal, maxNat, ConLeche.Cached.maxNatSizeDefault,
    ConLeche.Cached.natCountMax]
  simp [Nat.not_lt.mpr hb, Nat.not_lt.mpr hs]

omit [XHost] in
theorem shr_lt {w : BitVec 64} {n : Nat} (h : w >>> n ≠ 0#64) : n < 64 := by
  refine Nat.lt_of_not_le fun hn => h ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

end ConLecheX86.Prove.Nat.Big
