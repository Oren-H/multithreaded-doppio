import ConLecheX86.Prove.Nat.LimbHelp
import X86WP.Core
import X86WP.Heap.Narrow

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.PowLimbs

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot

/-- The ghost values of a call: the base (lent read-only), the exponent, the limb space (owned). -/
structure Args where
  pa : BitVec 64
  L : BitVec 64
  a : List (BitVec 64)
  e : Nat
  lsp : List (BitVec 64)

/-- The words per buffer: `|a| e + 1`. -/
abbrev Args.M (x : Args) : Nat := x.a.length * x.e + 1
/-- Buffer `i` of the limb space: `L + 8 M i`. -/
abbrev Args.slot (x : Args) (i : Nat) : BitVec 64 := x.L + BitVec.ofNat 64 (8 * (x.M * i))

variable [XHost] in
def powC : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* x.lsp)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = BitVec.ofNat 64 x.e ∧ t.regs.rcx.toBitVec = x.L ∧
    t.regs.r8.toBitVec = BitVec.ofNat 64 x.lsp.length ∧
    1 ≤ x.a.length ∧ 1 ≤ x.e ∧ x.a.length * x.e ≤ 2 ^ 22 ∧ x.lsp.length < 2 ^ 53 ∧ Canonical x.a
  post x _ s := ∃∗ l' : List (BitVec 64),
    ⌜LimbRes x.L x.lsp.length (natOfWords x.a ^ x.e) s.regs.rax.toBitVec s.regs.rdx.toBitVec l'⌝ ∗
      ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* l'))
  ends _ t a s := GiveUp t a s
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.L (8 * x.lsp.length)

variable [XHost]

set_option linter.unusedSectionVars false

/-- The frame below the entry's `rsp` from a cut whose `rsp` is `r = rsp₀ - 56`: the return cell and the four
saved registers. -/
abbrev frameTop (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The access facts of the frame at a cut whose `rsp` is `r = rsp₀ - 56`. -/
def FrameOK (dg : Nat) (r : BitVec 64) : Prop :=
  X86WP.WrOK r 64 ∧ X86WP.WrOK (r - 8#64 - BitVec.ofNat 64 dg) (dg + 8)

/-! ## Helpers (copies of `GcdLimbs`' local lemmas, in this namespace) -/

theorem frame_of_entry {r : BitVec 64} {dg : Nat} (hdg : dg + 64 < 2 ^ 64)
    (hW : X86WP.WrOK (r - BitVec.ofNat 64 (dg + 64)) (dg + 72)) : FrameOK dg (r - 56#64) := by
  refine ⟨hW.within ?_, hW.within ?_⟩
  · rw [X86WP.sub_sub_sub_cancel]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · have e : r - 56#64 - 8#64 - BitVec.ofNat 64 dg - (r - BitVec.ofNat 64 (dg + 64)) = 0#64 := by
      rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e]; simp

theorem drop_split {α : Type} (l : List α) (a m : Nat) : l.drop a = (l.drop a).take m ++ l.drop (a + m) := by
  rw [← List.drop_drop]; exact (List.take_append_drop m _).symm

theorem ofNat_add3 (L : BitVec 64) (a b : Nat) :
    L + BitVec.ofNat 64 a + BitVec.ofNat 64 b = L + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The words of buffer `i` at the start: `M` words from word `M i` of the limb space. -/
def Args.sl (x : Args) (i : Nat) : List (BitVec 64) := (x.lsp.drop (x.M * i)).take x.M

theorem sl_length (x : Args) (i : Nat) (h : x.M * i + x.M ≤ x.lsp.length) : (x.sl i).length = x.M := by
  simp only [Args.sl, List.length_take, List.length_drop]; lia

theorem slot_succ (x : Args) (i : Nat) : x.slot i + BitVec.ofNat 64 (8 * x.M) = x.slot (i + 1) := by
  simp only [Args.slot, ofNat_add3, Nat.mul_succ, Nat.mul_add]

/-- The limb space as the three buffers and the rest (`3 M ≤ C`). -/
theorem lsp_split (x : Args) (h : 3 * x.M ≤ x.lsp.length) :
    (x.L ↦₆₄* x.lsp) = (x.slot 0 ↦₆₄* x.sl 0) ∗ ((x.slot 1 ↦₆₄* x.sl 1) ∗ ((x.slot 2 ↦₆₄* x.sl 2) ∗
      (x.slot 3 ↦₆₄* x.lsp.drop (3 * x.M)))) := by
  have e0 : x.lsp = x.sl 0 ++ x.lsp.drop x.M := by
    unfold Args.sl; rw [Nat.mul_zero, List.drop_zero]; exact (List.take_append_drop _ _).symm
  have e1 : x.lsp.drop x.M = x.sl 1 ++ x.lsp.drop (2 * x.M) := by
    have h := drop_split x.lsp x.M x.M
    rw [show x.M + x.M = 2 * x.M by lia] at h
    unfold Args.sl; rw [Nat.mul_one]; exact h
  have e2 : x.lsp.drop (2 * x.M) = x.sl 2 ++ x.lsp.drop (3 * x.M) := by
    have h := drop_split x.lsp (2 * x.M) x.M
    rw [show 2 * x.M + x.M = 3 * x.M by lia] at h
    unfold Args.sl; rw [Nat.mul_comm x.M 2]; exact h
  have l0 := sl_length x 0 (by lia)
  have l1 := sl_length x 1 (by lia)
  have l2 := sl_length x 2 (by lia)
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  conv => lhs; rw [e0, e1, e2]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    ConLecheX86.WordArrays.pointsToWords64_append, l0, l1, l2, a0, slot_succ, slot_succ, slot_succ]

theorem any_base {A R : SepProp} : A ∗ R ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- The end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem pow_exh {dg : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    powC.Outcome (dg + 64) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

theorem canon_len_le {l a : List (BitVec 64)} (hc : Canonical l) (he : natOfWords l = natOfWords a) :
    l.length ≤ a.length := by
  refine Nat.le_of_not_lt fun h => ?_
  have := ConLecheX86.Limbs.natOfWords_lt_of_length_lt a l hc h
  lia

/-- `pilot_nat_add (a, [])` into a buffer longer than `a`: a canonical copy of `a`. -/
theorem add_copy {pa pb po : BitVec 64} {a o o' : List (BitVec 64)} {r : BitVec 64}
    (h : ConLecheX86.Pilot.AddResult ⟨pa, pb, po, a, [], o⟩ r o') (hlt : a.length < o.length)
    (hca : Canonical a) :
    o'.length = o.length ∧ r.toNat ≤ a.length ∧ natOfWords (o'.take r.toNat) = natOfWords a ∧
      Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  rw [ite_eq_right (by simp only [List.length_nil]; lia)] at h
  obtain ⟨_, hv, _, hc⟩ := h
  have hv' : natOfWords (o'.take r.toNat) = natOfWords a := by rw [hv]; simp [natOfWords]
  have hc' := hc hca (Or.inl rfl)
  have hle := canon_len_le hc' hv'
  simp only [List.length_take] at hle
  exact ⟨hl, by lia, hv', hc'⟩

/-- Buffer `i` of the limb space is writable. -/
theorem slot_wr (x : Args) (i : Nat) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hi : x.M * i + x.M ≤ x.lsp.length) : X86WP.WrOK (x.slot i) (8 * x.M) := by
  refine h.within ?_
  simp only [Args.slot, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  lia

theorem peel (r : BitVec 64) (d : Nat) (hd : d + 8 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (d + 8)) (d + 8) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d := by
  have ha : r - BitVec.ofNat 64 (d + 8) = r - 8#64 - BitVec.ofNat 64 d := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_top (n := 8) (by lia) hd, show d + 8 - 8 = d by lia, ha]

theorem canon_pos {l : List (BitVec 64)} (hc : Canonical l) (hn : l ≠ []) : 0 < natOfWords l := by
  have h1 := natOfWords_ge_of_canonical l hc hn
  have h2 := Nat.two_pow_pos (64 * (l.length - 1))
  lia

theorem m_eq (k e : Nat) : BitVec.ofNat 64 k * BitVec.ofNat 64 e + 1#64 = BitVec.ofNat 64 (k * e + 1) := by
  rw [← BitVec.ofNat_mul, BitVec.ofNat_add_ofNat]

/-! ## The entry: the frame, the room check, `R = 1`, `B = a` -/

/-! ## The loop: the room of a product, the splits -/

theorem len_pos {l : List (BitVec 64)} (h : l ≠ []) : 1 ≤ l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- **The room of a product**: two canonical, nonzero factors whose product is at most `a ^ e₀` have together
at most `|a| e₀ + 1` words. -/
theorem fit {X Y a : List (BitVec 64)} {e0 : Nat} (hX : Canonical X) (hY : Canonical Y) (hX0 : X ≠ [])
    (hY0 : Y ≠ []) (h : natOfWords X * natOfWords Y ≤ natOfWords a ^ e0) (he : 1 ≤ e0) :
    X.length + Y.length ≤ a.length * e0 + 1 := by
  have h1 := natOfWords_ge_of_canonical X hX hX0
  have h2 := natOfWords_ge_of_canonical Y hY hY0
  have h3 : natOfWords a ^ e0 < 2 ^ (64 * (a.length * e0)) := by
    rw [← Nat.mul_assoc, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (natOfWords_lt a) (by lia)
  have h4 : 2 ^ (64 * (X.length - 1) + 64 * (Y.length - 1)) < 2 ^ (64 * (a.length * e0)) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul h1 h2) h) h3
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have := len_pos hX0
  have := len_pos hY0
  lia

theorem take_split (p : BitVec 64) (l : List (BitVec 64)) (n : Nat) (hn : n ≤ l.length) :
    (p ↦₆₄* l) = (p ↦₆₄* l.take n) ∗ ((p + BitVec.ofNat 64 (8 * n)) ↦₆₄* l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hn]

theorem take_ne {l : List (BitVec 64)} {n : Nat} (h1 : 1 ≤ n) (hl : n ≤ l.length) : l.take n ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_take, List.length_nil] at this
  lia

theorem take_len {l : List (BitVec 64)} {n : Nat} (hl : n ≤ l.length) : (l.take n).length = n := by
  simp only [List.length_take]; lia

theorem toBV_ofNat_toNat (b : BitVec 64) {n : Nat} (h : b.toNat = n) : b = BitVec.ofNat 64 n := by
  rw [← h]; simp

/-- What the caller reads after `nat_mul` on two canonical, nonzero factors with room for both. -/
theorem mul_step {pa pb po : BitVec 64} {X Y o o' : List (BitVec 64)} {r : BitVec 64}
    (h : MulResult ⟨pa, pb, po, X, Y, o⟩ r o') (hfit : X.length + Y.length ≤ o.length)
    (hX : Canonical X) (hY : Canonical Y) (hX0 : 0 < natOfWords X) (hY0 : 0 < natOfWords Y) :
    o'.length = o.length ∧ 1 ≤ r.toNat ∧ r.toNat ≤ X.length + Y.length ∧
      natOfWords (o'.take r.toNat) = natOfWords X * natOfWords Y ∧ Canonical (o'.take r.toNat) := by
  obtain ⟨hl, h⟩ := h
  rw [ite_eq_right (show ¬ (o.length < X.length + Y.length) by lia)] at h
  obtain ⟨hr, hv, _, hc⟩ := h
  have hv' : natOfWords (o'.take r.toNat) = natOfWords X * natOfWords Y := hv
  have hpos : 0 < natOfWords X * natOfWords Y := Nat.mul_pos hX0 hY0
  refine ⟨hl, ?_, hr, hv', hc hX hY⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0] at hv'; simp at hv'; lia

theorem wr_prefix {p : BitVec 64} {n n' : Nat} (h : X86WP.WrOK p n) (hn : n' ≤ n) : X86WP.WrOK p n' :=
  h.within (by simp; lia)

theorem slot_wr3 (x : Args) (i : Nat) (hi : i < 3) (h : X86WP.WrOK x.L (8 * x.lsp.length))
    (hle : 3 * x.M ≤ x.lsp.length) : X86WP.WrOK (x.slot i) (8 * x.M) :=
  slot_wr x i h (by have := Nat.mul_le_mul_left x.M (show i ≤ 2 by lia); lia)

/-! ## The squaring and the answer -/

/-- The buffer at place `j` of the limb space when `R` is at `iR`, `B` at `iB` and `T` at the third place. -/
def pick (iR iB : Nat) (wR wB wT : List (BitVec 64)) (j : Nat) : List (BitVec 64) :=
  if j = iR then wR else if j = iB then wB else wT

theorem pick_self (iR iB : Nat) (wR wB wT : List (BitVec 64)) : pick iR iB wR wB wT iR = wR := ite_eq_left rfl

theorem pick_len {iR iB : Nat} {wR wB wT : List (BitVec 64)} {M : Nat} (hR : wR.length = M) (hB : wB.length = M)
    (hT : wT.length = M) (j : Nat) : (pick iR iB wR wB wT j).length = M := by
  unfold pick
  split
  · exact hR
  · split
    · exact hB
    · exact hT

/-- The limb space as one word list again: the three buffers in their places, then the rest. -/
theorem lsp_join (x : Args) {A B C rest : List (BitVec 64)} (hA : A.length = x.M) (hB : B.length = x.M)
    (hC : C.length = x.M) :
    (x.L ↦₆₄* (A ++ (B ++ (C ++ rest)))) =
      (x.slot 0 ↦₆₄* A) ∗ ((x.slot 1 ↦₆₄* B) ∗ ((x.slot 2 ↦₆₄* C) ∗ (x.slot 3 ↦₆₄* rest))) := by
  have a0 : x.L = x.slot 0 := by simp [Args.slot]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append,
    ConLecheX86.WordArrays.pointsToWords64_append, hA, hB, hC, a0, slot_succ, slot_succ, slot_succ]

theorem pick_take (x : Args) {iR iB : Nat} (hiR : iR < 3) {wR wB wT rest : List (BitVec 64)}
    (hR : wR.length = x.M) (hB : wB.length = x.M) (hT : wT.length = x.M) {n : Nat} (hn : n ≤ x.M) :
    ((pick iR iB wR wB wT 0 ++ (pick iR iB wR wB wT 1 ++ (pick iR iB wR wB wT 2 ++ rest))).drop
      (x.M * iR)).take n = wR.take n := by
  have l0 := pick_len (iR := iR) (iB := iB) hR hB hT 0
  have l1 := pick_len (iR := iR) (iB := iB) hR hB hT 1
  obtain rfl | rfl | rfl : iR = 0 ∨ iR = 1 ∨ iR = 2 := by lia
  · rw [Nat.mul_zero, List.drop_zero, pick_self, List.take_append_of_le_length (by lia)]
  · rw [Nat.mul_one, List.drop_left' l0, pick_self, List.take_append_of_le_length (by lia)]
  · rw [show x.M * 2 = (pick 2 iB wR wB wT 0).length + (pick 2 iB wR wB wT 1).length by lia, ← List.drop_drop,
      List.drop_left, List.drop_left, pick_self, List.take_append_of_le_length (by lia)]

/-! ## The function -/

end ConLecheX86.Prove.Nat.PowLimbs
