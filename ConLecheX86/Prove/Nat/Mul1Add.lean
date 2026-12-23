import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86Text.Nat6

open Kraken.X64

open ConLecheX86 ConLecheX86.Limbs Kraken.X64.Parser X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Nat.Mul1Add

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
nat_mul1add:
  cmpq %rsi, %r9
  jbe nat_mul1add__nofit
  movq %rdx, %r10
  xorl %r11d, %r11d⸩

def b1 : Program := ⸨prog|
nat_mul1add__loop:
  cmpq %rsi, %r11
  jae nat_mul1add__end
  movq (%rdi,%r11,8), %rax
  mulq %r10
  addq %rcx, %rax
  adcq $0, %rdx
  movq %rax, (%r8,%r11,8)
  movq %rdx, %rcx
  incq %r11
  jmp nat_mul1add__loop⸩

def b2 : Program := ⸨prog|
nat_mul1add__end:
  movq %rcx, (%r8,%rsi,8)
  leaq 1(%rsi), %rax⸩

def b3 : Program := ⸨prog|
nat_mul1add__strip:
  testq %rax, %rax
  je nat_mul1add__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_mul1add__done
  decq %rax
  jmp nat_mul1add__strip⸩

def b4 : Program := ⸨prog|
nat_mul1add__done:
  retq⸩

def b5 : Program := ⸨prog|
nat_mul1add__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Nat6.fn.nat_mul1add := by rfl

/-! ## The contract -/

/-- `NOFIT = 2^64 - 1`: the result does not fit in the caller's buffer. -/
def NOFIT : BitVec 64 := BitVec.allOnes 64

/-- The ghost values of a call: the two buffers' addresses, the words they hold at entry, the multiplier and
the addend. -/
structure Args where
  pa : BitVec 64
  po : BitVec 64
  a : List (BitVec 64)
  o : List (BitVec 64)
  m : BitVec 64
  c : BitVec 64

/-- What the caller reads after the call: the returned `r` and the out buffer's words `o'`. -/
def MulResult (x : Args) (r : BitVec 64) (o' : List (BitVec 64)) : Prop :=
  o'.length = x.o.length ∧
  if x.o.length ≤ x.a.length then r = NOFIT ∧ o' = x.o
  else r.toNat ≤ x.a.length + 1 ∧
    natOfWords (o'.take r.toNat) = natOfWords x.a * x.m.toNat + x.c.toNat ∧
    Canonical (o'.take r.toNat) ∧
    o'.drop (x.a.length + 1) = x.o.drop (x.a.length + 1)

/-- System V: rdi a.ptr, rsi a.len, rdx m, rcx c, r8 out.ptr, r9 out.cap. -/
def ArgRegs (x : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.m ∧ t.regs.rcx.toBitVec = x.c ∧
    t.regs.r8.toBitVec = x.po ∧ t.regs.r9.toBitVec = BitVec.ofNat 64 x.o.length ∧
    x.a.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53

/-- The contract of `nat_mul1add`, disjoint buffers: `a` lent read-only, `out` owned. No stack beyond the
return cell. -/
def mulC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)
  args x t := ArgRegs x t
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗
    ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o'))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length)

/-- The out buffer at the strip loop: the loop's words, the last carry word, the rest of `o`. -/
def outF (x : Args) : List (BitVec 64) :=
  ((mulLoop x.a x.m x.c x.a.length).1 ++ [(mulLoop x.a x.m x.c x.a.length).2]) ++ x.o.drop (x.a.length + 1)

/-! ## Machine words and the out buffer, word by word -/

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem out_take (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) : (W ++ o.drop i).take i = W :=
  List.take_left' hW

theorem out_drop (W o : List (BitVec 64)) {i : Nat} (hW : W.length = i) :
    (W ++ o.drop i).drop (i + 1) = o.drop (i + 1) := by
  subst hW; simp [List.drop_append, List.drop_drop, Nat.add_comm]

theorem new_take (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).take i = W := by
  subst hW; rw [List.append_assoc, List.take_left' rfl]

theorem new_getD (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).getD i 0#64 = v := by
  subst hW; simp [List.getD_eq_getElem?_getD]

theorem new_drop (W o : List (BitVec 64)) (v : BitVec 64) {i : Nat} (hW : W.length = i) :
    ((W ++ [v]) ++ o.drop (i + 1)).drop (i + 1) = o.drop (i + 1) :=
  List.drop_left' (by simp [hW])

theorem mulLoop_succ_fst (A : List (BitVec 64)) (m c : BitVec 64) (i : Nat) :
    (mulLoop A m c (i + 1)).1 =
      (mulLoop A m c i).1 ++ [BitVec.ofNat 64 ((A.getD i 0#64).toNat * m.toNat + (mulLoop A m c i).2.toNat)] := rfl

theorem mulLoop_succ_snd (A : List (BitVec 64)) (m c : BitVec 64) (i : Nat) :
    (mulLoop A m c (i + 1)).2 =
      BitVec.ofNat 64 (((A.getD i 0#64).toNat * m.toNat + (mulLoop A m c i).2.toNat) / 2 ^ 64) := rfl

/-- `mulq; addq %rcx, %rax`: the low word of `v * m + k`. -/
theorem lo_eq (v m k : BitVec 64) : k + v * m = BitVec.ofNat 64 (v.toNat * m.toNat + k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `mulq; addq %rcx, %rax; adcq $0, %rdx`: the high word of `v * m + k`. -/
theorem hi_eq (v m k : BitVec 64) :
    BitVec.ofInt 64 ((v.unsigned * m.unsigned) >>> 64) +
        BitVec.ofNat 64 (decide (18446744073709551616 ≤ k.toNat + (v * m).toNat)).toNat =
      BitVec.ofNat 64 ((v.toNat * m.toNat + k.toNat) / 2 ^ 64) := by
  rw [X86WP.mul_hi_eq, BitVec.ofNat_add_ofNat, BitVec.toNat_mul]
  congr 1
  have hk := k.isLt
  generalize v.toNat * m.toNat = P
  by_cases h : 18446744073709551616 ≤ k.toNat + P % 2 ^ 64
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- An owned word array around cell `j - 1`, with the cell's address `a + j * 8 - 8` (a load at
`-8(%a,%j,8)`). -/
theorem words_splitPrev (a j : BitVec 64) (ws : List (BitVec 64)) (h0 : 0 < j.toNat) (hj : j.toNat ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄* ws.drop j.toNat) := by
  have hj1 : (j - 1#64).toNat = j.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have e : a + (j - 1#64) * 8#64 = a + j * 8#64 - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hj1]
    have := j.isLt
    omega
  have := ConLecheX86.WordArrays.words_splitB a (j - 1#64) ws (by omega)
  rw [hj1, e, show j.toNat - 1 + 1 = j.toNat by omega, BitVec.sub_add_cancel] at this
  exact this

theorem outF_length (x : Args) (h : x.a.length < x.o.length) : (outF x).length = x.o.length := by
  simp only [outF, List.length_append, List.length_drop, mulLoop_length, List.length_singleton]; omega

/-! ## The cut table (disjoint buffers) -/

inductive Cut | entry | loop | strip

variable [XHost]

def FrameRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The access facts at the loop head, at the registers that hold the buffers; in place,
`rdi` and `r8` hold the same address. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_mul1add" | .loop => "nat_mul1add__loop" | .strip => "nat_mul1add__strip"
  pre
    | .entry => fun s => FrameRegs t s ∧ mulC.args x s ∧ mulC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => FrameRegs t s ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.r8.toBitVec = x.po ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.r10.toBitVec = x.m ∧
        x.a.length < x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.r11.toBitVec.toNat ≤ x.a.length ∧
        s.regs.rcx.toBitVec = (mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).2 ∧ Acc x s
    | .strip => fun s => FrameRegs t s ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.r8.toBitVec = x.po ∧
        x.a.length < x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.rax.toBitVec.toNat ≤ x.a.length + 1 ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.a.length + 1 → (outF x).getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mulC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗
          (s.regs.r8.toBitVec ↦₆₄* ((mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).1 ++
            x.o.drop s.regs.r11.toBitVec.toNat))) ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.r8.toBitVec ↦₆₄* outF x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => (x.a.length - s.regs.r11.toBitVec.toNat) + x.a.length + 2
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-! ## The results at the returns -/

omit [XHost] in
theorem result_nofit (x : Args) (hfit : x.o.length ≤ x.a.length) : MulResult x NOFIT x.o := by
  unfold MulResult
  exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]; exact ⟨rfl, rfl⟩⟩

omit [XHost] in
theorem result_strip (x : Args) (rv : BitVec 64) (hao : x.a.length < x.o.length)
    (hr : rv.toNat ≤ x.a.length + 1)
    (hz : ∀ j, rv.toNat ≤ j → j < x.a.length + 1 → (outF x).getD j 0#64 = 0#64)
    (htop : rv.toNat = 0 ∨ (outF x).getD (rv.toNat - 1) 0#64 ≠ 0#64) :
    MulResult x rv (outF x) := by
  have hlenF := outF_length x hao
  have hl1 : ((mulLoop x.a x.m x.c x.a.length).1 ++ [(mulLoop x.a x.m x.c x.a.length).2]).length =
      x.a.length + 1 := by
    simp only [List.length_append, mulLoop_length, List.length_singleton]
  obtain ⟨hv, hc⟩ := strip_exit (outF x) hr (by omega) hz htop
  unfold MulResult
  refine ⟨hlenF, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨hr, ?_, hc, ?_⟩
  · rw [hv, outF, List.take_left' hl1, natOfWords_concat, mulLoop_length]
    have := mulLoop_value x.a x.m x.c x.a.length
    rw [natOfWords_take_of_le _ (Nat.le_refl _)] at this
    rw [Nat.mul_comm (2 ^ _)]; exact this
  · rw [outF, List.drop_left' hl1]

/-- A return of `nat_mul1add`: what the contract's outcome asks, from the result relation and the memory. -/
theorem mr_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : MulResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* o')) ∗ R)) :
    mulC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mulC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mulC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hsi, hr10, hao, ho, hi, hcx, hacc⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hn53 : x.a.length < 2 ^ 53 := by omega
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by
    rw [hsi, BitVec.toNat_ofNat]; omega
  xrun hk
  · rename_i hlt
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hlenO : s.regs.r11.toBitVec.toNat <
        ((mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).1 ++ x.o.drop s.regs.r11.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, mulLoop_length]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hlt,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlenO,
      out_take _ _ (mulLoop_length _ _ _ _), out_drop _ _ (mulLoop_length _ _ _ _)]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hsi, hr10, hao, ho, by rw [hi1]; omega, ?_, hrA, hwO, hrS⟩
      rw [hi1, mulLoop_succ_snd, hi_eq, hcx, hr10]
    · rw [hi1]
      have hlen' : s.regs.r11.toBitVec.toNat <
          ((mulLoop x.a x.m x.c (s.regs.r11.toBitVec.toNat + 1)).1 ++
            x.o.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_drop, mulLoop_length]; omega
      rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hlt,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', mulLoop_succ_fst,
        new_take _ _ _ (mulLoop_length _ _ _ _), new_getD _ _ _ (mulLoop_length _ _ _ _),
        new_drop _ _ _ (mulLoop_length _ _ _ _)]
      rw [lo_eq (x.a.getD _ 0#64) s.regs.r10.toBitVec s.regs.rcx.toBitVec, hcx, hr10] at hm
      xsep hm
    · rw [hi1]; omega
  · rename_i hge
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r11.toBitVec.toNat = x.a.length := by omega
    have hlen : s.regs.rsi.toBitVec.toNat <
        ((mulLoop x.a x.m x.c x.a.length).1 ++ x.o.drop x.a.length).length := by
      rw [hsn, List.length_append, List.length_drop, mulLoop_length]; omega
    rw [hn, ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen, hsn,
      out_take _ _ (mulLoop_length _ _ _ _), out_drop _ _ (mulLoop_length _ _ _ _)]
    rw [hn] at hcx
    have hr1 : (s.regs.rsi.toBitVec + 1#64).toNat = x.a.length + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .strip
    · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hao, ho, by rw [hr1]; exact Nat.le_refl _, hwO, hrS, ?_⟩
      intro j h1 h2; rw [hr1] at h1; omega
    · have hlen' : s.regs.rsi.toBitVec.toNat < (outF x).length := by
        rw [hsn]; simp only [outF, List.length_append, List.length_drop, mulLoop_length, List.length_singleton]
        omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen', hsn, outF,
        new_take _ _ _ (mulLoop_length _ _ _ _), new_getD _ _ _ (mulLoop_length _ _ _ _),
        new_drop _ _ _ (mulLoop_length _ _ _ _)]
      rw [hcx] at hm
      xsep hm
    · rw [hr1]; omega

theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mulC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hao, ho, hr, hwO, hrS, hz⟩ := hpre
  have hlenF : (outF x).length = x.o.length := outF_length x hao
  xrun hk
  · rename_i hnz
    have h0 : 0 < s.regs.rax.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rax.toBitVec.toNat with h | h
      · have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    rw [words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega)]
    have hr1 : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      rename_i hz0
      xcut .strip
      · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hao, ho, by rw [hr1]; omega, hwO, hrS, ?_⟩
        rw [hr1]
        exact strip_step (outF x) h0 hz hz0
      · rw [words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega)]
        xsep hm
      · rw [hr1]; omega
    ·
      rename_i hnz0
      xend
      rw [← words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega), hdi, hr8, hsp] at hm
      refine mr_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine result_strip x _ hao hr hz (Or.inr ?_)
      intro he; rw [he] at hnz0; exact absurd hnz0 (by decide)
  ·
    rename_i hz0
    xend
    rw [hdi, hr8, hsp] at hm
    refine mr_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_strip x _ hao hr hz (Or.inl ?_)
    rw [hz0]; rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mulC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, ho53⟩, ⟨hra, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [mulC] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hon : s.regs.r9.toBitVec.toNat = x.o.length := by rw [hr9, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hfit _
    simp only [BitVec.ult, hsn, hon, decide_eq_true_eq] at hfit
    xcut .loop
    · exact ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hsi, hdx, hfit, ho53, Nat.zero_le _, hcx, hrA, hwO, hrS⟩
    · simp only [mulC] at hm
      simp only [mulLoop, List.drop_zero, List.nil_append]
      rw [hdi, hr8]
      xsep hm
    · show x.a.length - 0 + x.a.length + 2 < 2 ^ 64; omega
  ·
    rename_i hfit
    simp only [BitVec.ult, hsn, hon, decide_eq_false_iff_not] at hfit
    xend
    simp only [mulC] at hm
    rw [hsp] at hm
    exact mr_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm

/-- **`nat_mul1add` meets its contract, disjoint buffers**, on every host that holds its code, at every
placement `k`: the composition of the three regions. -/
theorem nat_mul1add_meets_code {k : Nat} (hk : XInfixAt code k) :
    mulC.Meets 0 (Kraken.Labels.label! "nat_mul1add") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t | .strip => r_strip hk x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-! ## In place: `po = pa`, the input `a` is the first `|a|` words of the out buffer -/

/-- The contract of `nat_mul1add` in place: one buffer `o` at `po = pa`, holding `a` in its first `|a|`
words; on return it holds `o'` as `MulResult` says. -/
def mulIPC : Contract Args where
  pre x _ := x.po ↦₆₄* x.o
  args x t := ArgRegs x t ∧ x.pa = x.po ∧ x.a = x.o.take x.a.length ∧ x.a.length ≤ x.o.length
  post x _ s := ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o')
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.WrOK x.po (8 * x.o.length)

omit [XHost] in
/-- In place, word `i < |a|` of the out buffer is still `a[i]` when the loop reaches it. -/
theorem ip_getD (x : Args) (hx : x.a = x.o.take x.a.length) (W : List (BitVec 64)) {i : Nat}
    (hW : W.length = i) (hi : i < x.a.length) :
    (W ++ x.o.drop i).getD i 0#64 = x.a.getD i 0#64 := by
  subst hW
  conv => rhs; rw [hx]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_drop, Nat.add_zero, List.getElem?_take, hi, ite_true]

def cutsIP (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_mul1add" | .loop => "nat_mul1add__loop" | .strip => "nat_mul1add__strip"
  pre
    | .entry => fun s => FrameRegs t s ∧ mulIPC.args x s ∧ mulIPC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => FrameRegs t s ∧
        s.regs.rdi.toBitVec = x.po ∧ s.regs.r8.toBitVec = x.po ∧ x.a = x.o.take x.a.length ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.r10.toBitVec = x.m ∧
        x.a.length < x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.r11.toBitVec.toNat ≤ x.a.length ∧
        s.regs.rcx.toBitVec = (mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).2 ∧ Acc x s
    | .strip => fun s => FrameRegs t s ∧
        s.regs.r8.toBitVec = x.po ∧
        x.a.length < x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.rax.toBitVec.toNat ≤ x.a.length + 1 ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.a.length + 1 → (outF x).getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mulIPC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((s.regs.r8.toBitVec ↦₆₄* ((mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).1 ++
            x.o.drop s.regs.r11.toBitVec.toNat)) ∗ R))
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.r8.toBitVec ↦₆₄* outF x) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => (x.a.length - s.regs.r11.toBitVec.toNat) + x.a.length + 2
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-- A return of `nat_mul1add` in place. -/
theorem mr_ret_ip {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (o' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : MulResult x st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.po ↦₆₄* o') ∗ R)) :
    mulIPC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mulIPC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right o' (SepProp.pure_intro hres)

theorem r_loop_ip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsIP x R ra t).Region (mulIPC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hx, hsi, hr10, hao, ho, hi, hcx, hacc⟩ := hpre
  obtain ⟨hrA, hwO, hrS⟩ := hacc
  have hn53 : x.a.length < 2 ^ 53 := by omega
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by
    rw [hsi, BitVec.toNat_ofNat]; omega
  have h88 : s.regs.r8.toBitVec = s.regs.rdi.toBitVec := by rw [hr8, hdi]
  xrun hk
  · rename_i hlt
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hlenO : s.regs.r11.toBitVec.toNat <
        ((mulLoop x.a x.m x.c s.regs.r11.toBitVec.toNat).1 ++ x.o.drop s.regs.r11.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_drop, mulLoop_length]; omega
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlenO,
      out_take _ _ (mulLoop_length _ _ _ _), out_drop _ _ (mulLoop_length _ _ _ _),
      ip_getD x hx _ (mulLoop_length _ _ _ _) hlt]
    rw [h88]
    xrun hk
    rw [← h88]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi, hr8, hx, hsi, hr10, hao, ho, by rw [hi1]; omega, ?_, hrA, hwO, hrS⟩
      rw [hi1, mulLoop_succ_snd, hi_eq, hcx, hr10]
    · rw [hi1]
      have hlen' : s.regs.r11.toBitVec.toNat <
          ((mulLoop x.a x.m x.c (s.regs.r11.toBitVec.toNat + 1)).1 ++
            x.o.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_drop, mulLoop_length]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', mulLoop_succ_fst,
        new_take _ _ _ (mulLoop_length _ _ _ _), new_getD _ _ _ (mulLoop_length _ _ _ _),
        new_drop _ _ _ (mulLoop_length _ _ _ _)]
      rw [lo_eq (x.a.getD _ 0#64) s.regs.r10.toBitVec s.regs.rcx.toBitVec, hcx, hr10] at hm
      xsep hm
    · rw [hi1]; omega
  · rename_i hge
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.r11.toBitVec.toNat = x.a.length := by omega
    have hlen : s.regs.rsi.toBitVec.toNat <
        ((mulLoop x.a x.m x.c x.a.length).1 ++ x.o.drop x.a.length).length := by
      rw [hsn, List.length_append, List.length_drop, mulLoop_length]; omega
    rw [hn, ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen, hsn,
      out_take _ _ (mulLoop_length _ _ _ _), out_drop _ _ (mulLoop_length _ _ _ _)]
    rw [hn] at hcx
    have hr1 : (s.regs.rsi.toBitVec + 1#64).toNat = x.a.length + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .strip
    · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hr8, hao, ho, by rw [hr1]; exact Nat.le_refl _, hwO, hrS, ?_⟩
      intro j h1 h2; rw [hr1] at h1; omega
    · have hlen' : s.regs.rsi.toBitVec.toNat < (outF x).length := by
        rw [hsn]; simp only [outF, List.length_append, List.length_drop, mulLoop_length, List.length_singleton]
        omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.rsi.toBitVec _ hlen', hsn, outF,
        new_take _ _ _ (mulLoop_length _ _ _ _), new_getD _ _ _ (mulLoop_length _ _ _ _),
        new_drop _ _ _ (mulLoop_length _ _ _ _)]
      rw [hcx] at hm
      xsep hm
    · rw [hr1]; omega

theorem r_strip_ip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsIP x R ra t).Region (mulIPC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hr8, hao, ho, hr, hwO, hrS, hz⟩ := hpre
  have hlenF : (outF x).length = x.o.length := outF_length x hao
  xrun hk
  · rename_i hnz
    have h0 : 0 < s.regs.rax.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rax.toBitVec.toNat with h | h
      · have : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
        rw [this] at hnz; exact absurd hnz (by decide)
      · exact h
    rw [words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega)]
    have hr1 : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    xrun hk
    · rename_i hz0
      xcut .strip
      · refine ⟨⟨hsp, hsaved, hdf, hkept⟩, hr8, hao, ho, by rw [hr1]; omega, hwO, hrS, ?_⟩
        rw [hr1]
        exact strip_step (outF x) h0 hz hz0
      · rw [words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega)]
        xsep hm
      · rw [hr1]; omega
    · rename_i hnz0
      xend
      rw [← words_splitPrev _ s.regs.rax.toBitVec (outF x) h0 (by omega), hr8, hsp] at hm
      refine mr_ret_ip _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine result_strip x _ hao hr hz (Or.inr ?_)
      intro he; rw [he] at hnz0; exact absurd hnz0 (by decide)
  · rename_i hz0
    xend
    rw [hr8, hsp] at hm
    refine mr_ret_ip _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    refine result_strip x _ hao hr hz (Or.inl ?_)
    rw [hz0]; rfl

theorem r_entry_ip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsIP x R ra t).Region (mulIPC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, ⟨⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, ho53⟩, hpo, hx, hle⟩,
    ⟨hra, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [mulIPC] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hon : s.regs.r9.toBitVec.toNat = x.o.length := by rw [hr9, BitVec.toNat_ofNat]; omega
  xrun hk
  · rename_i hfit _
    simp only [BitVec.ult, hsn, hon, decide_eq_true_eq] at hfit
    xcut .loop
    · exact ⟨⟨hsp, hsaved, hdf, hkept⟩, hdi.trans hpo, hr8, hx, hsi, hdx, hfit, ho53, Nat.zero_le _, hcx,
        hrA, hwO, hrS⟩
    · simp only [mulIPC] at hm
      simp only [mulLoop, List.drop_zero, List.nil_append]
      rw [hr8]
      xsep hm
    · show x.a.length - 0 + x.a.length + 2 < 2 ^ 64; omega
  · rename_i hfit
    simp only [BitVec.ult, hsn, hon, decide_eq_false_iff_not] at hfit
    xend
    simp only [mulIPC] at hm
    rw [hsp] at hm
    exact mr_ret_ip x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (result_nofit x (by omega)) hm

/-- **`nat_mul1add` meets its contract in place.** -/
theorem nat_mul1add_inplace_meets_code {k : Nat} (hk : XInfixAt code k) :
    mulIPC.Meets 0 (Kraken.Labels.label! "nat_mul1add") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cutsIP x R ra t).runs_label
    (fun | .entry => r_entry_ip hk x R ra t | .loop => r_loop_ip hk x R ra t
         | .strip => r_strip_ip hk x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-! ## The results, about the reader's reading of the pinned text -/

/-- The code the reader reads from the pinned text of `nat_mul1add` meets `mulIPC` (in place, `po = pa`). -/
theorem nat_mul1add_inplace_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Nat6.fn.nat_mul1add k) :
    mulIPC.Meets 0 (Kraken.Labels.label! "nat_mul1add") :=
  nat_mul1add_inplace_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Nat.Mul1Add
