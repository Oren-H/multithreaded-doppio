import ConLecheX86.Prove.Nat.Mul
import ConLecheX86.F2.Prove.Nat.MulCode
import ConLecheX86.F2.Prove.Nat.MulZero
import ConLecheX86.F2.Prove.Nat.ColNew

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Mul

open ConLecheX86.Prove.Nat
open ConLecheX86.F2.Prove.Nat.Col (col_lo' col_hi')
open ConLecheX86.Prove.Nat.Mul (colLoop rowLoop colStep outW carry outW_succ carry_succ colLoop_length rowLoop_length ClearRegs ColRegs ClearAcc ColAcc result_top result_dec result_nofit result_zero mul_ret words_cell words_cell_set wordsRO_cell0 getD_append_left rep_take rep_getD rep_drop_succ rep_drop ult_ofNat addr_of_eq)

/-! ## The factors exchanged -/

/-- The factors exchanged. -/
def swp (x : MulArgs) : MulArgs := ⟨x.pb, x.pa, x.po, x.b, x.a, x.o⟩

/-- The result does not depend on the order of the factors. -/
theorem swp_result {x : MulArgs} {r : BitVec 64} {o' : List (BitVec 64)} (h : MulResult (swp x) r o') :
    MulResult x r o' := by
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, ?_⟩
  have e : (swp x).a.length + (swp x).b.length = x.a.length + x.b.length := Nat.add_comm _ _
  rw [e] at h
  change if x.o.length < x.a.length + x.b.length then _ else _ at h
  by_cases hc : x.o.length < x.a.length + x.b.length
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, h2.trans (Nat.mul_comm _ _), h3, fun ha hb => h4 hb ha⟩

/-! ## The cut table -/

inductive Cut
  | entry | count | countA4 | countA | countB4 | countB
  | ordered (y : MulArgs) | clear4 (y : MulArgs) | clear (y : MulArgs) | row (y : MulArgs) (i : Nat) | col (y : MulArgs) (i : Nat)
  | col4 (y : MulArgs) (i : Nat) | colDone (y : MulArgs) (i : Nat) | rowsDone (y : MulArgs)
  | zeroRows4 (y : MulArgs) (i : Nat) | zeroPass (y : MulArgs) (i : Nat) | zeroRow (y : MulArgs) (i : Nat)

variable [XHost]

/-- The registers before the rows, but for the two lengths. -/
def Base (y : MulArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = y.pa ∧ s.regs.rdx.toBitVec = y.pb ∧ s.regs.r8.toBitVec = y.po ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (y.a.length + y.b.length) ∧
  0 < y.a.length ∧ 0 < y.b.length ∧ (y.a.length + y.b.length) ≤ y.o.length ∧ y.a.length < 2 ^ 53 ∧ y.b.length < 2 ^ 53 ∧ y.o.length < 2 ^ 53

/-- The registers before the rows: the factors of `y`, the out buffer, the length of the product. -/
def Regs0 (y : MulArgs) (t s : MachineData) : Prop :=
  Base y t s ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 y.a.length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 y.b.length

/-- The access facts before the rows, at the registers that hold the buffers. -/
def Acc0 (y : MulArgs) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * y.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * y.b.length) ∧
  X86WP.WrOK s.regs.r8.toBitVec (8 * y.o.length) ∧ StackAt 8 s.regs.rsp.toBitVec

/-- The registers at a row's start and at its end (the column counter is free, the carry is given). -/
def RowRegs (y : MulArgs) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
  Kept t s ∧ i < y.a.length ∧ 0 < y.b.length ∧
  s.regs.rdi.toBitVec = y.pa + BitVec.ofNat 64 (8 * i) ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 (y.a.length - i) ∧
  s.regs.r8.toBitVec = y.po + BitVec.ofNat 64 (8 * i) ∧
  s.regs.r9.toBitVec = y.pb ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 y.b.length ∧
  (y.a.length + y.b.length) ≤ y.o.length ∧ y.a.length < 2 ^ 53 ∧ y.b.length < 2 ^ 53 ∧ y.o.length < 2 ^ 53

/-- The registers behind the last row. -/
def DoneRegs (y : MulArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ 0 < y.a.length ∧ 0 < y.b.length ∧
  s.regs.r8.toBitVec = y.po + BitVec.ofNat 64 (8 * y.a.length) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 y.b.length ∧
  (y.a.length + y.b.length) ≤ y.o.length ∧ y.a.length < 2 ^ 53 ∧ y.b.length < 2 ^ 53 ∧ y.o.length < 2 ^ 53

/-- The words `a[i, i + n)` are zero. -/
def Zeros (y : MulArgs) (i n : Nat) : Prop := ∀ p, i ≤ p → p < i + n → y.a.getD p 0#64 = 0#64

/-- The memory before the rows: the grant whole, the inputs lent, the out buffer `o`. -/
def Mem0 (y : MulArgs) (R : SepProp) (ra : Int64) (s : MachineData) (o : List (BitVec 64)) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
    (((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b) ∗ (y.po ↦₆₄* o)) ∗ R)

/-- The memory in the rows: the length of the product pushed, the out words `W` before the words behind the product. -/
def Mem1 (y : MulArgs) (R : SepProp) (ra : Int64) (s : MachineData) (W : List (BitVec 64)) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (y.a.length + y.b.length)) ∗
    (((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b) ∗ (y.po ↦₆₄* (W ++ y.o.drop (y.a.length + y.b.length)))) ∗ R)

def cuts (x : MulArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_mul" | .count => "nat_mul__count" | .countA4 => "nat_mul__count_a4" | .countA => "nat_mul__count_a" | .countB4 => "nat_mul__count_b4"
    | .countB => "nat_mul__count_b" | .ordered _ => "nat_mul__ordered" | .clear4 _ => "nat_mul__clear4"
    | .clear _ => "nat_mul__clear" | .row .. => "nat_mul__row" | .col .. => "nat_mul__col" | .col4 .. => "nat_mul__col4" | .colDone .. => "nat_mul__col_done"
    | .rowsDone _ => "nat_mul__rows_done" | .zeroRows4 .. => "nat_mul__zero_rows4" | .zeroPass .. => "nat_mul__zero_pass" | .zeroRow .. => "nat_mul__zero_row"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ natMulC.args x s ∧ natMulC.acc x s ∧ StackAt 8 s.regs.rsp.toBitVec
    | .count => fun s => Regs0 x t s ∧ Acc0 x s
    | .countA4 => fun s => Base x t s ∧ s.regs.rsi.toBitVec + 3#64 = BitVec.ofNat 64 x.a.length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
        s.regs.r10.toBitVec.toNat + 4 ≤ x.a.length ∧ Acc0 x s
    | .countA => fun s => Regs0 x t s ∧ s.regs.r10.toBitVec.toNat ≤ x.a.length ∧ Acc0 x s
    | .countB4 => fun s => Base x t s ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.rcx.toBitVec + 3#64 = BitVec.ofNat 64 x.b.length ∧
        s.regs.r10.toBitVec.toNat + 4 ≤ x.b.length ∧ Acc0 x s
    | .countB => fun s => Regs0 x t s ∧ s.regs.r10.toBitVec.toNat ≤ x.b.length ∧ Acc0 x s
    | .ordered y => fun s => (y = x ∨ y = swp x) ∧ Regs0 y t s ∧ Acc0 y s
    | .clear4 y => fun s => (y = x ∨ y = swp x) ∧ ClearRegs y t s ∧ s.regs.r11.toBitVec + 3#64 = BitVec.ofNat 64 (y.a.length + y.b.length) ∧
        s.regs.r10.toBitVec.toNat + 4 ≤ y.a.length + y.b.length ∧ ClearAcc y s
    | .clear y => fun s => (y = x ∨ y = swp x) ∧ ClearRegs y t s ∧
        s.regs.r10.toBitVec.toNat ≤ (y.a.length + y.b.length) ∧ ClearAcc y s
    | .row y i => fun s => (y = x ∨ y = swp x) ∧ RowRegs y t i s ∧ ColAcc y i s
    | .col y i => fun s => (y = x ∨ y = swp x) ∧ ColRegs y t i s ∧ ColAcc y i s
    | .col4 y i => fun s => (y = x ∨ y = swp x) ∧ ColRegs y t i s ∧ s.regs.r10.toBitVec.toNat + 4 ≤ y.b.length ∧ ColAcc y i s
    | .colDone y i => fun s => (y = x ∨ y = swp x) ∧ RowRegs y t i s ∧
        s.regs.r11.toBitVec = carry y i y.b.length ∧ ColAcc y i s
    | .rowsDone y => fun s => (y = x ∨ y = swp x) ∧ DoneRegs y t s ∧ X86WP.RdOK (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 8#64 - 8#64) 8 ∧
        X86WP.RdOK s.regs.rsp.toBitVec 16
    | .zeroRows4 y i => fun s => (y = x ∨ y = swp x) ∧ RowRegs y t i s ∧ y.a.getD i 0#64 = 0#64 ∧ Zeros y i s.regs.r10.toBitVec.toNat ∧
        s.regs.r11.toBitVec + 4#64 = BitVec.ofNat 64 (y.a.length - i) ∧ s.regs.r10.toBitVec.toNat + 4 < y.a.length - i ∧ ColAcc y i s
    | .zeroPass y i => fun s => (y = x ∨ y = swp x) ∧ RowRegs y t i s ∧ y.a.getD i 0#64 = 0#64 ∧ Zeros y i s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat < y.a.length - i ∧ ColAcc y i s
    | .zeroRow y i => fun s => (y = x ∨ y = swp x) ∧ RowRegs y t i s ∧ y.a.getD i 0#64 = 0#64 ∧ ColAcc y i s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (natMulC.pre x t.noMem ∗ R))
    | .count | .countA4 | .countA | .countB4 | .countB => fun s => SepProp.Satisfies (Mem0 x R ra s x.o)
    | .ordered y => fun s => SepProp.Satisfies (Mem0 y R ra s y.o)
    | .clear4 y | .clear y => fun s => SepProp.Satisfies (Mem0 y R ra s (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++
        y.o.drop s.regs.r10.toBitVec.toNat))
    | .row y i | .zeroRows4 y i | .zeroPass y i | .zeroRow y i => fun s => SepProp.Satisfies (Mem1 y R ra s (outW y i 0))
    | .col y i | .col4 y i => fun s => SepProp.Satisfies (Mem1 y R ra s (outW y i s.regs.r10.toBitVec.toNat))
    | .colDone y i => fun s => SepProp.Satisfies (Mem1 y R ra s (outW y i y.b.length))
    | .rowsDone y => fun s => SepProp.Satisfies (Mem1 y R ra s (rowLoop y.a y.b y.a.length))
  meas
    | .entry => fun _ => 2 ^ 120
    | .count => fun _ => 2 ^ 119 + 2 ^ 118 + 2 ^ 117
    | .countA4 => fun s => 2 ^ 119 + 2 ^ 118 + 2 ^ 60 + (x.a.length - s.regs.r10.toBitVec.toNat)
    | .countA => fun s => 2 ^ 119 + 2 ^ 118 + (x.a.length - s.regs.r10.toBitVec.toNat)
    | .countB4 => fun s => 2 ^ 119 + 2 ^ 60 + (x.b.length - s.regs.r10.toBitVec.toNat)
    | .countB => fun s => 2 ^ 119 + (x.b.length - s.regs.r10.toBitVec.toNat)
    | .ordered _ => fun _ => 2 ^ 118
    | .clear4 y => fun s => 2 ^ 117 + 2 ^ 60 + ((y.a.length + y.b.length) - s.regs.r10.toBitVec.toNat)
    | .clear y => fun s => 2 ^ 117 + ((y.a.length + y.b.length) - s.regs.r10.toBitVec.toNat)
    | .row y i => fun _ => (y.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
    | .col y i | .col4 y i => fun s => (y.a.length - i) * 2 ^ 55 + (y.b.length + 1 - s.regs.r10.toBitVec.toNat)
    | .colDone y i => fun _ => (y.a.length - i) * 2 ^ 55
    | .zeroRows4 y i => fun s => (y.a.length - i) * 2 ^ 55 + 2 ^ 53 + (y.a.length - s.regs.r10.toBitVec.toNat)
    | .zeroPass y i => fun _ => (y.a.length - i) * 2 ^ 55 + 2
    | .zeroRow y i => fun _ => (y.a.length - i) * 2 ^ 55 + 1
    | .rowsDone _ => fun _ => 0

/-- A return: the result for `y` is the result for `x`, the two inputs as they were. -/
theorem ret_of {x y : MulArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (hy : y = x ∨ y = swp x)
    (o' : List (BitVec 64)) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : MulResult y st.regs.rax.toBitVec o')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
      (((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b) ∗ (y.po ↦₆₄* o')) ∗ R)) :
    natMulC.Outcome 8 x R ra t ⟨st, ra⟩ := by
  rcases hy with rfl | rfl
  · exact mul_ret o' hrsp hdf hsaved hkept hres hm
  · refine mul_ret o' hrsp hdf hsaved hkept (swp_result hres) ?_
    simp only [swp] at hm
    rw [SepProp.sepConj_left_comm (x.pb ↦₆₄ᵣ* x.b)] at hm
    exact hm

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53⟩, ⟨hra, hrb, hwo⟩, hstk⟩ :=
    hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  have hrS : X86WP.RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by decide)
  simp only [natMulC_eq] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have h9n : s.regs.r9.toBitVec.toNat = x.o.length := by rw [hr9, BitVec.toNat_ofNat]; omega
  have hsum : (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec).toNat = x.a.length + x.b.length := by
    rw [BitVec.toNat_add, hsn, hcn]; omega
  have hax : s.regs.rsi.toBitVec + s.regs.rcx.toBitVec = BitVec.ofNat 64 (x.a.length + x.b.length) := by
    rw [hsi, hcx, BitVec.ofNat_add]
  have hA0 : (s.regs.rsi.toBitVec == 0#64) = false → 0 < x.a.length := fun h => by
    rcases Nat.eq_zero_or_pos x.a.length with e | e
    · simp only [beq_eq_false_iff_ne, ne_eq] at h
      exact absurd (BitVec.eq_of_toNat_eq (by rw [hsn, e]; rfl)) h
    · exact e
  have hB0 : (s.regs.rcx.toBitVec == 0#64) = false → 0 < x.b.length := fun h => by
    rcases Nat.eq_zero_or_pos x.b.length with e | e
    · simp only [beq_eq_false_iff_ne, ne_eq] at h
      exact absurd (BitVec.eq_of_toNat_eq (by rw [hcn, e]; rfl)) h
    · exact e
  have hFit : s.regs.r9.toBitVec.ult (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec) = false →
      ¬ x.o.length < x.a.length + x.b.length := fun h => by
    simpa only [BitVec.ult, hsum, h9n, decide_eq_false_iff_not] using h
  as_aux_lemma =>
    xrun hk
    ·
      have h0 := hFit (by assumption)
      have h1 := hA0 (by assumption)
      xcut .count
      · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hax, h1, hB0 (by assumption), Nat.not_lt.mp h0, ha53,
          hb53, ho53⟩, hsi, hcx⟩, hrA, hrB, hwO, hstk⟩
      · simp only [natMulC_eq] at hm
        simp only [Mem0]
        xsep hm
    ·
      have h0 := hFit (by assumption)
      xcut (.ordered x)
      · exact ⟨Or.inl rfl, ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hax, hA0 (by assumption), hB0 (by assumption),
          Nat.not_lt.mp h0, ha53, hb53, ho53⟩, hsi, hcx⟩, hrA, hrB, hwO, hstk⟩
      · simp only [natMulC_eq] at hm
        simp only [Mem0]
        xsep hm
    ·
      have h0 := hFit (by assumption)
      have h1 := hA0 (by assumption)
      xcut .count
      · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hax, h1, hB0 (by assumption), Nat.not_lt.mp h0, ha53,
          hb53, ho53⟩, hsi, hcx⟩, hrA, hrB, hwO, hstk⟩
      · simp only [natMulC_eq] at hm
        simp only [Mem0]
        xsep hm
    ·
      rename_i hfit
      simp only [BitVec.ult, hsum, h9n, decide_eq_true_eq] at hfit
      xend
      rw [hsp] at hm
      exact mul_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (result_nofit x hfit) hm
    ·
      have h0 := hFit (by assumption)
      have ha0 : s.regs.rsi.toBitVec = 0#64 := by assumption
      xend
      rw [hsp] at hm
      exact mul_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (result_zero x h0 (Or.inl (by rw [← hsn, ha0]; rfl))) hm
    ·
      have h0 := hFit (by assumption)
      have hb0 : s.regs.rcx.toBitVec = 0#64 := by assumption
      xend
      rw [hsp] at hm
      exact mul_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (result_zero x h0 (Or.inr (by rw [← hcn, hb0]; rfl))) hm

theorem r_count {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.count) := by
  xenter hk
  obtain ⟨hreg, hacc⟩ := hpre
  obtain ⟨hB, hsi, hcx⟩ := id hreg
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    have h3 : BitVec.ult 3#64 s.regs.rsi.toBitVec = true := by assumption
    simp only [BitVec.ult, hsn, BitVec.toNat_ofNat, decide_eq_true_eq] at h3
    xcut .countA4
    · exact ⟨hB, hsi, hcx, by show (0#64).toNat + 4 ≤ _; simp; omega, hacc⟩
    · exact hm
    · show 2 ^ 119 + 2 ^ 118 + 2 ^ 60 + (x.a.length - (0#64).toNat) < 2 ^ 119 + 2 ^ 118 + 2 ^ 117
      omega
  ·
    xcut .countA
    · exact ⟨hreg, by show (0#64).toNat ≤ _; simp, hacc⟩
    · exact hm
    · show 2 ^ 119 + 2 ^ 118 + (x.a.length - (0#64).toNat) < 2 ^ 119 + 2 ^ 118 + 2 ^ 117
      omega

theorem r_countA4 {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.countA4) := by
  xenter hk
  obtain ⟨hB, hsi, hcx, h4, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  obtain ⟨hrA, hrB, hwO, hstk⟩ := id hacc
  have hcn : s.regs.rsi.toBitVec.toNat + 3 = x.a.length := by
    have h := congrArg BitVec.toNat hsi
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Mem0]
  rw [← hdi, wordsRO_four _ s.regs.r10.toBitVec x.a h4]
  as_aux_lemma =>
    xrun hk
    ·
      have h : BitVec.ult (s.regs.r10.toBitVec + 4#64) s.regs.rsi.toBitVec = true := by assumption
      simp only [BitVec.ult, hi4, decide_eq_true_eq] at h
      xcut .countA4
      · exact ⟨hB, hsi, hcx, by show (s.regs.r10.toBitVec + 4#64).toNat + 4 ≤ _; rw [hi4]; omega, hacc⟩
      · simp only [Mem0]
        rw [← hdi, wordsRO_four _ s.regs.r10.toBitVec x.a h4]
        xsep hm
      · show 2 ^ 119 + 2 ^ 118 + 2 ^ 60 + (x.a.length - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega
    ·
      xcut .countA
      · exact ⟨⟨hB, hsi, hcx⟩, by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hi4]; exact h4, hacc⟩
      · simp only [Mem0]
        rw [← hdi, wordsRO_four _ s.regs.r10.toBitVec x.a h4]
        xsep hm
      · show 2 ^ 119 + 2 ^ 118 + (x.a.length - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega

theorem r_countA {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.countA) := by
  xenter hk
  obtain ⟨hreg, hi, hacc⟩ := hpre
  obtain ⟨hB, hsi, hcx⟩ := id hreg
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  obtain ⟨hrA, hrB, hwO, hstk⟩ := id hacc
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  as_aux_lemma =>
    xrun hk
    ·
      have hlt : BitVec.ult s.regs.r10.toBitVec s.regs.rsi.toBitVec = true := by assumption
      simp only [BitVec.ult, hsn, decide_eq_true_eq] at hlt
      have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [Mem0]
      rw [← hdi, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hlt]
      xrun hk
      xcut .countA
      · exact ⟨hreg, by show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; rw [hi1]; exact hlt, hacc⟩
      · simp only [Mem0]
        rw [← hdi, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a hlt]
        xsep hm
      · show 2 ^ 119 + 2 ^ 118 + (x.a.length - (s.regs.r10.toBitVec + 1#64).toNat) < _
        rw [hi1]; omega
    ·
      have h3 : BitVec.ult 3#64 s.regs.rcx.toBitVec = true := by assumption
      simp only [BitVec.ult, hcn, BitVec.toNat_ofNat, decide_eq_true_eq] at h3
      xcut .countB4
      · exact ⟨hB, hsi, hcx, by show (0#64).toNat + 4 ≤ _; simp; omega, hacc⟩
      · exact hm
      · show 2 ^ 119 + 2 ^ 60 + (x.b.length - (0#64).toNat) < _
        omega
    ·
      xcut .countB
      · exact ⟨hreg, by show (0#64).toNat ≤ _; simp, hacc⟩
      · exact hm
      · show 2 ^ 119 + (x.b.length - (0#64).toNat) < _
        omega

theorem r_countB4 {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.countB4) := by
  xenter hk
  obtain ⟨hB, hsi, hcx, h4, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  obtain ⟨hrA, hrB, hwO, hstk⟩ := id hacc
  have hcn : s.regs.rcx.toBitVec.toNat + 3 = x.b.length := by
    have h := congrArg BitVec.toNat hcx
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Mem0]
  rw [← hdx, wordsRO_four _ s.regs.r10.toBitVec x.b h4]
  as_aux_lemma =>
    xrun hk
    ·
      have h : BitVec.ult (s.regs.r10.toBitVec + 4#64) s.regs.rcx.toBitVec = true := by assumption
      simp only [BitVec.ult, hi4, decide_eq_true_eq] at h
      xcut .countB4
      · exact ⟨hB, hsi, hcx, by show (s.regs.r10.toBitVec + 4#64).toNat + 4 ≤ _; rw [hi4]; omega, hacc⟩
      · simp only [Mem0]
        rw [← hdx, wordsRO_four _ s.regs.r10.toBitVec x.b h4]
        xsep hm
      · show 2 ^ 119 + 2 ^ 60 + (x.b.length - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega
    ·
      xcut .countB
      · exact ⟨⟨hB, hsi, hcx⟩, by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hi4]; exact h4, hacc⟩
      · simp only [Mem0]
        rw [← hdx, wordsRO_four _ s.regs.r10.toBitVec x.b h4]
        xsep hm
      · show 2 ^ 119 + (x.b.length - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega

theorem r_countB {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.countB) := by
  xenter hk
  obtain ⟨hreg, hi, hacc⟩ := hpre
  obtain ⟨hB, hsi, hcx⟩ := id hreg
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  obtain ⟨hrA, hrB, hwO, hstk⟩ := id hacc
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  as_aux_lemma =>
    xrun hk
    ·
      have hlt : BitVec.ult s.regs.r10.toBitVec s.regs.rcx.toBitVec = true := by assumption
      simp only [BitVec.ult, hcn, decide_eq_true_eq] at hlt
      have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [Mem0]
      rw [← hdx, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hlt]
      xrun hk
      xcut .countB
      · exact ⟨hreg, by show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; rw [hi1]; exact hlt, hacc⟩
      · simp only [Mem0]
        rw [← hdx, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b hlt]
        xsep hm
      · show 2 ^ 119 + (x.b.length - (s.regs.r10.toBitVec + 1#64).toNat) < _
        rw [hi1]; omega
    ·
      xcut (.ordered x)
      · exact ⟨Or.inl rfl, hreg, hacc⟩
      · exact hm
      · show 2 ^ 118 < 2 ^ 119 + _
        omega
    ·
      xcut (.ordered (swp x))
      · exact ⟨Or.inr rfl, ⟨⟨hsp, hsaved, hdf, hkept, hdx, hdi, hr8,
          by show s.regs.rax.toBitVec = BitVec.ofNat 64 (x.b.length + x.a.length); rw [Nat.add_comm]; exact hrax, hb0, ha0,
          by show x.b.length + x.a.length ≤ x.o.length; omega, hb53, ha53, ho53⟩, hcx, hsi⟩, hrB, hrA, hwO, hstk⟩
      · simp only [Mem0, swp]
        simp only [Mem0] at hm
        xsep hm
      · show 2 ^ 118 < 2 ^ 119 + _
        omega

theorem r_ordered {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.ordered y) := by
  xenter hk
  obtain ⟨hy, ⟨hB, hsi, hcx⟩, ⟨hrA, hrB, hwO, hstk⟩⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hB
  have hxn : s.regs.rax.toBitVec.toNat = y.a.length + y.b.length := by rw [hrax, BitVec.toNat_ofNat]; omega
  have hm0 : ∀ (q : MachineData) (m : DataMem), q.regs.rsp = s.regs.rsp → m ⊨ Mem0 y R ra s y.o → m ⊨ Mem0 y R ra q (List.replicate (0#64).toNat 0#64 ++ y.o.drop (0#64).toNat) := by
    intro q m h hm
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, List.nil_append, List.drop_zero]
    simp only [Mem0] at hm ⊢
    rw [h]; exact hm
  xrun hk
  ·
    xcut (.clear y)
    · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩,
        by show (0#64).toNat ≤ _; simp, hrA, hrB, hwO, hstk⟩
    · exact hm0 _ _ rfl hm
    · show 2 ^ 117 + (y.a.length + y.b.length - (0#64).toNat) < 2 ^ 118
      omega
  ·
    have h3 : BitVec.ult 3#64 s.regs.rax.toBitVec = true := by assumption
    simp only [BitVec.ult, hxn, BitVec.toNat_ofNat, decide_eq_true_eq] at h3
    xcut (.clear4 y)
    · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩,
        hrax, by show (0#64).toNat + 4 ≤ _; simp; omega, hrA, hrB, hwO, hstk⟩
    · exact hm0 _ _ rfl hm
    · show 2 ^ 117 + 2 ^ 60 + (y.a.length + y.b.length - (0#64).toNat) < 2 ^ 118
      omega

theorem r_clear4 {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.clear4 y) := by
  xenter hk
  obtain ⟨hy, hreg, h11, h4, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hr9, hcx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩ := id hreg
  obtain ⟨hrA, hrB, hwO, hstk⟩ := id hacc
  have hrn : s.regs.r11.toBitVec.toNat + 3 = y.a.length + y.b.length := by
    have h := congrArg BitVec.toNat h11
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen : 0 + s.regs.r10.toBitVec.toNat + 4 ≤ (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++ y.o.drop s.regs.r10.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_replicate, List.length_drop]; omega
  have hq : s.regs.r8.toBitVec = y.po + BitVec.ofNat 64 (8 * 0) := by rw [hr8]; simp
  have hset : set4 (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++ y.o.drop s.regs.r10.toBitVec.toNat) (0 + s.regs.r10.toBitVec.toNat) 0#64 0#64 0#64 0#64 =
      List.replicate (s.regs.r10.toBitVec.toNat + 4) 0#64 ++ y.o.drop (s.regs.r10.toBitVec.toNat + 4) := by
    rw [Nat.zero_add]; exact rep_set4 s.regs.r10.toBitVec.toNat y.o (by omega)
  simp only [Mem0]
  rw [words_four y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ 0 hq hlen]
  as_aux_lemma =>
    xrun hk
    ·
      have h : BitVec.ult (s.regs.r10.toBitVec + 4#64) s.regs.r11.toBitVec = true := by assumption
      simp only [BitVec.ult, hi4, decide_eq_true_eq] at h
      xcut (.clear4 y)
      · exact ⟨hy, hreg, h11, by show (s.regs.r10.toBitVec + 4#64).toNat + 4 ≤ _; rw [hi4]; omega, hacc⟩
      · show m ⊨ _
        simp only [Mem0]
        rw [hi4, ← hset, ← words_four_set y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ 0 hq hlen]
        xsep hm
      · show 2 ^ 117 + 2 ^ 60 + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega
    ·
      xcut (.clear y)
      · exact ⟨hy, hreg, by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hi4]; exact h4, hacc⟩
      · show m ⊨ _
        simp only [Mem0]
        rw [hi4, ← hset, ← words_four_set y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ 0 hq hlen]
        xsep hm
      · show 2 ^ 117 + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega

theorem r_clear {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.clear y) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hr9, hcx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩, hc,
    hrA, hrB, hwO, hstk⟩ := hpre
  have ⟨hsr, hsw⟩ := hstk
  have hn64 : y.a.length + y.b.length < 2 ^ 64 := by omega
  simp only [Mem0]
  as_aux_lemma =>
    xrun hk
    ·
      rename_i hlt
      rw [hrax, ult_ofNat _ hn64] at hlt
      simp only [decide_eq_true_eq] at hlt
      have hlen : s.regs.r10.toBitVec.toNat < (List.replicate s.regs.r10.toBitVec.toNat 0#64 ++
          y.o.drop s.regs.r10.toBitVec.toNat).length := by
        simp only [List.length_append, List.length_replicate, List.length_drop]; omega
      rw [← hr8, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen]
      have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xrun hk
      xcut (.clear y)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hr9, hcx, hr8, hrax, ha0, hb0, hfit, ha53, hb53, ho53⟩,
          by show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; rw [hi1]; exact hlt, hrA, hrB, hwO, hstk⟩
      · show m ⊨ _
        have hlen' : s.regs.r10.toBitVec.toNat < (List.replicate (s.regs.r10.toBitVec.toNat + 1) 0#64 ++
            y.o.drop (s.regs.r10.toBitVec.toNat + 1)).length := by
          simp only [List.length_append, List.length_replicate, List.length_drop]; omega
        simp only [Mem0]
        rw [hi1, ← hr8, ConLecheX86.WordArrays.words_splitB _ s.regs.r10.toBitVec _ hlen',
          rep_take _ _ _ (by omega), rep_getD _ _ _ (by omega), rep_drop_succ]
        rw [rep_take _ _ _ (by omega), rep_drop] at hm
        xsep hm
      · show 2 ^ 117 + (_ - (s.regs.r10.toBitVec + 1#64).toNat) < _
        rw [hi1]; omega
    ·
      have hge : BitVec.ult s.regs.r10.toBitVec s.regs.rax.toBitVec = false := by assumption
      rw [hrax, ult_ofNat _ hn64] at hge
      simp only [decide_eq_false_iff_not] at hge
      have hcn : s.regs.r10.toBitVec.toNat = y.a.length + y.b.length := by omega
      have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
      xcut (.row y 0)
      · refine ⟨hy, ⟨?_, hsaved, hdf, hkept, ha0, hb0, ?_, ?_, ?_, hr9, hcx, hfit, ha53,
          hb53, ho53⟩, by rw [Nat.sub_zero]; exact hrA, hrB, by rw [Nat.sub_zero]; exact hwO, hsr⟩
        · show _ = s.regs.rsp.toBitVec - 8#64 + 8#64
          rw [BitVec.sub_add_cancel, hsp']
        · show s.regs.rdi.toBitVec = _; rw [hdi]; simp
        · show s.regs.rsi.toBitVec = _; rw [hsi]; simp
        · show s.regs.r8.toBitVec = _; rw [hr8]; simp
      · show m ⊨ _
        rw [hrax, hcn] at hm
        simp only [Mem1, outW, colLoop, rowLoop]
        rw [BitVec.sub_add_cancel]
        xsep hm
      · show (y.a.length - 0) * 2 ^ 55 + 2 ^ 54 + 2 < _
        omega

theorem r_row {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.row y i) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩,
    hrA, hrB, hwO, hrS⟩ := hpre
  simp only [Mem1]
  rw [wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
  as_aux_lemma =>
    xrun hk
    ·
      xcut (.col y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, by show (0#64).toNat ≤ _; simp,
          by simp only [carry, colLoop, BitVec.toNat_zero], hfit, ha53, hb53, ho53⟩, hrA, hrB, hwO, hrS⟩
      · simp only [Mem1]
        rw [wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        show m ⊨ _
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + (y.b.length + 1 - (0#64).toNat) < (y.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega
    ·
      have h4 : BitVec.ult s.regs.rcx.toBitVec 4#64 = false := by assumption
      have h4' : 4 ≤ y.b.length := by
        simp only [BitVec.ult, hcx, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h4
        omega
      xcut (.col4 y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, by show (0#64).toNat ≤ _; simp,
          by simp only [carry, colLoop, BitVec.toNat_zero], hfit, ha53, hb53, ho53⟩, by show (0#64).toNat + 4 ≤ _; simpa using h4',
          hrA, hrB, hwO, hrS⟩
      · simp only [Mem1]
        rw [wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        show m ⊨ _
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + (y.b.length + 1 - (0#64).toNat) < (y.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega
    ·
      have hz : y.a.getD i 0#64 = 0#64 := by assumption
      xcut (.zeroRow y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩, hz, hrA, hrB, hwO, hrS⟩
      · simp only [Mem1]
        rw [wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + 1 < (y.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
        omega
    ·
      have hz : y.a.getD i 0#64 = 0#64 := by assumption
      have h4 : BitVec.ult 4#64 s.regs.rsi.toBitVec = true := by assumption
      have hsn : s.regs.rsi.toBitVec.toNat = y.a.length - i := by rw [hsi, BitVec.toNat_ofNat]; omega
      simp only [BitVec.ult, hsn, BitVec.toNat_ofNat, decide_eq_true_eq] at h4
      xcut (.zeroRows4 y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩, hz,
          fun p h1 h2 => absurd h2 (by show ¬ p < i + (0#64).toNat; simp; omega), hsi, by show (0#64).toNat + 4 < _; simp; omega, hrA, hrB, hwO, hrS⟩
      · simp only [Mem1]
        rw [wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + 2 ^ 53 + (y.a.length - (0#64).toNat) < (y.a.length - i) * 2 ^ 55 + 2 ^ 54 + 2
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega

theorem r_col {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.col y i) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hj, hr11, hfit, ha53, hb53, ho53⟩,
    hrA, hrB, hwO, hrS⟩ := hpre
  have hb64 : y.b.length < 2 ^ 64 := by omega
  have hWl : (outW y i s.regs.r10.toBitVec.toNat).length = y.a.length + y.b.length := by
    simp only [outW, colLoop_length, rowLoop_length]
  simp only [Mem1]
  as_aux_lemma =>
    xrun hk
    ·
      have hge : BitVec.ult s.regs.r10.toBitVec s.regs.rcx.toBitVec = false := by assumption
      rw [hcx, ult_ofNat _ hb64] at hge
      simp only [decide_eq_false_iff_not] at hge
      have hjeq : s.regs.r10.toBitVec.toNat = y.b.length := by omega
      xcut (.colDone y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩, by rw [← hjeq]; exact hr11,
          hrA, hrB, hwO, hrS⟩
      · simp only [Mem1]
        rw [hjeq] at hm
        exact hm
      · show (y.a.length - i) * 2 ^ 55 < (y.a.length - i) * 2 ^ 55 + (y.b.length + 1 - s.regs.r10.toBitVec.toNat)
        omega
    ·
      rename_i hlt
      rw [hcx, ult_ofNat _ hb64] at hlt
      simp only [decide_eq_true_eq] at hlt
      have hlen : i + s.regs.r10.toBitVec.toNat <
          (outW y i s.regs.r10.toBitVec.toNat ++ List.drop (y.a.length + y.b.length) y.o).length := by
        rw [List.length_append, hWl]; omega
      rw [← hr9, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec y.b hlt,
        wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi,
        words_cell y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ i hr8 hlen]
      have hj1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hgw := getD_append_left (outW y i s.regs.r10.toBitVec.toNat) (List.drop (y.a.length + y.b.length) y.o)
        (p := i + s.regs.r10.toBitVec.toNat) (by omega)
      xrun hk
      xcut (.col y i)
      · refine ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, ?_, ?_, hfit, ha53, hb53, ho53⟩,
          hrA, hrB, hwO, hrS⟩
        · show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; rw [hj1]; exact hlt
        · show _ = carry y i (s.regs.r10.toBitVec + 1#64).toNat
          rw [col_hi', hj1, carry_succ, hgw, ← hr11]
      · show m ⊨ _
        rw [col_lo', hgw, hr11] at hm
        have hset : (outW y i s.regs.r10.toBitVec.toNat ++ List.drop (y.a.length + y.b.length) y.o).set
            (i + s.regs.r10.toBitVec.toNat) (BitVec.ofNat 64 ((y.b.getD s.regs.r10.toBitVec.toNat 0#64).toNat *
              (y.a.getD i 0#64).toNat + (carry y i s.regs.r10.toBitVec.toNat).toNat +
              ((outW y i s.regs.r10.toBitVec.toNat).getD (i + s.regs.r10.toBitVec.toNat) 0#64).toNat)) =
            outW y i (s.regs.r10.toBitVec.toNat + 1) ++ List.drop (y.a.length + y.b.length) y.o := by
          rw [List.set_append_left _ _ (by omega), outW_succ]
        simp only [Mem1]
        rw [hj1, ← hset, ← words_cell_set y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ i hr8 hlen, ← hr9,
          ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec y.b hlt,
          wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        xsep hm
      · show _ + (_ - (s.regs.r10.toBitVec + 1#64).toNat) < _
        rw [hj1]; omega

theorem r_col4 {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.col4 y i) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hj, hr11, hfit, ha53, hb53, ho53⟩, h4,
    hrA, hrB, hwO, hrS⟩ := hpre
  have hWl : (outW y i s.regs.r10.toBitVec.toNat).length = y.a.length + y.b.length := by
    simp only [outW, colLoop_length, rowLoop_length]
  have hlen : i + s.regs.r10.toBitVec.toNat + 4 ≤
      (outW y i s.regs.r10.toBitVec.toNat ++ List.drop (y.a.length + y.b.length) y.o).length := by
    rw [List.length_append, hWl]; omega
  simp only [Mem1]
  rw [← hr9, wordsRO_four _ s.regs.r10.toBitVec y.b h4, wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi,
    words_four y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ i hr8 hlen]
  have hsum : i + s.regs.r10.toBitVec.toNat + 4 ≤ y.a.length + y.b.length := by omega
  have c0 := carry_four y i s.regs.r10.toBitVec.toNat 0 (y.o.drop (y.a.length + y.b.length)) (by omega)
  have c1 := (carry_four y i s.regs.r10.toBitVec.toNat 1 (y.o.drop (y.a.length + y.b.length)) (by omega)).trans
    (show _ = carry y i (s.regs.r10.toBitVec.toNat + 2) from rfl)
  have c2 := (carry_four y i s.regs.r10.toBitVec.toNat 2 (y.o.drop (y.a.length + y.b.length)) (by omega)).trans
    (show _ = carry y i (s.regs.r10.toBitVec.toNat + 3) from rfl)
  have c3 := (carry_four y i s.regs.r10.toBitVec.toNat 3 (y.o.drop (y.a.length + y.b.length)) (by omega)).trans
    (show _ = carry y i (s.regs.r10.toBitVec.toNat + 4) from rfl)
  have hround := outW_four y i s.regs.r10.toBitVec.toNat (y.o.drop (y.a.length + y.b.length)) hsum
  simp only [Nat.add_zero, colSum] at c0 c1 c2 c3 hround
  xstep 7
  rw [hr11, col_hi', col_lo' (y.b.getD s.regs.r10.toBitVec.toNat 0#64) (y.a.getD i 0#64), c0]
  xstep 7
  rw [col_hi', col_lo' (y.b.getD (s.regs.r10.toBitVec.toNat + 1) 0#64) (y.a.getD i 0#64), c1]
  xstep 7
  rw [col_hi', col_lo' (y.b.getD (s.regs.r10.toBitVec.toNat + 2) 0#64) (y.a.getD i 0#64), c2]
  xstep 7
  rw [col_hi', col_lo' (y.b.getD (s.regs.r10.toBitVec.toNat + 3) 0#64) (y.a.getD i 0#64), c3]
  have hj4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  as_aux_lemma =>
    xrun hk
    ·
      have h8 : s.regs.rcx.toBitVec.ult (s.regs.r10.toBitVec + 8#64) = false := by assumption
      have h8' : s.regs.r10.toBitVec.toNat + 4 + 4 ≤ y.b.length := by
        simp only [BitVec.ult, hcx, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h8
        omega
      xcut (.col4 y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hj4]; exact h4,
          by show _ = carry y i (s.regs.r10.toBitVec + 4#64).toNat; rw [hj4], hfit, ha53, hb53, ho53⟩,
          by show (s.regs.r10.toBitVec + 4#64).toNat + 4 ≤ _; rw [hj4]; exact h8', hrA, hrB, hwO, hrS⟩
      · show m ⊨ _
        simp only [Mem1]
        rw [hj4, hround, ← words_four_set y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ i hr8 hlen, ← hr9,
          wordsRO_four _ s.regs.r10.toBitVec y.b h4, wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        xsep hm
      · show _ + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hj4]; omega
    ·
      xcut (.col y i)
      · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, by show (s.regs.r10.toBitVec + 4#64).toNat ≤ _; rw [hj4]; exact h4,
          by show _ = carry y i (s.regs.r10.toBitVec + 4#64).toNat; rw [hj4], hfit, ha53, hb53, ho53⟩, hrA, hrB, hwO, hrS⟩
      · show m ⊨ _
        simp only [Mem1]
        rw [hj4, hround, ← words_four_set y.po s.regs.r8.toBitVec s.regs.r10.toBitVec _ i hr8 hlen, ← hr9,
          wordsRO_four _ s.regs.r10.toBitVec y.b h4, wordsRO_cell0 y.pa s.regs.rdi.toBitVec y.a i hdi hi]
        xsep hm
      · show _ + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hj4]; omega

theorem r_colDone {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.colDone y i) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩, hr11,
    hrA, hrB, hwO, hrS⟩ := hpre
  have hWl : (outW y i y.b.length).length = y.a.length + y.b.length := by
    simp only [outW, colLoop_length, rowLoop_length]
  have hcn : s.regs.rcx.toBitVec.toNat = y.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hlen : i + s.regs.rcx.toBitVec.toNat <
      (outW y i y.b.length ++ List.drop (y.a.length + y.b.length) y.o).length := by
    rw [List.length_append, hWl]; omega
  have hsn : s.regs.rsi.toBitVec.toNat = y.a.length - i := by rw [hsi, BitVec.toNat_ofNat]; omega
  have e1 : (outW y i y.b.length ++ List.drop (y.a.length + y.b.length) y.o).set
      (i + s.regs.rcx.toBitVec.toNat) s.regs.r11.toBitVec =
      outW y (i + 1) 0 ++ List.drop (y.a.length + y.b.length) y.o := by
    rw [hr11, hcn, List.set_append_left _ _ (by rw [hWl]; omega)]
    simp only [outW, carry, colLoop, rowLoop]
  simp only [Mem1]
  rw [words_cell y.po s.regs.r8.toBitVec s.regs.rcx.toBitVec _ i hr8 hlen]
  as_aux_lemma =>
    xrun hk
    ·
      have hz : (s.regs.rsi.toBitVec - 1#64 == 0#64) = false := by assumption
      have hi1 : i + 1 < y.a.length := by
        have : s.regs.rsi.toBitVec - 1#64 ≠ 0#64 := by simpa using hz
        have h2 : (s.regs.rsi.toBitVec - 1#64).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simp [h]))
        simp only [BitVec.toNat_sub, hsn, BitVec.toNat_ofNat] at h2; omega
      xcut (.row y (i + 1))
      · refine ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi1, hb0, ?_, ?_, ?_, hr9, hcx, hfit,
          ha53, hb53, ho53⟩, ?_, hrB, ?_, hrS⟩
        · show s.regs.rdi.toBitVec + 8#64 = _
          rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
        · show s.regs.rsi.toBitVec - 1#64 = _
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, hsn, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
        · show s.regs.r8.toBitVec + 8#64 = _
          rw [hr8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
        · show X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) _
          refine hrA.within ?_
          rw [X86WP.bv_add_sub_cancel_left]; show 8 + _ ≤ _; omega
        · show X86WP.WrOK (s.regs.r8.toBitVec + 8#64) _
          refine hwO.within ?_
          rw [X86WP.bv_add_sub_cancel_left]; show 8 + _ ≤ _; omega
      · show m ⊨ _
        simp only [Mem1]
        rw [← e1, ← words_cell_set y.po s.regs.r8.toBitVec s.regs.rcx.toBitVec _ i hr8 hlen]
        xsep hm
      · show (y.a.length - (i + 1)) * 2 ^ 55 + 2 ^ 54 + 2 < (y.a.length - i) * 2 ^ 55
        omega
    ·
      have hz : s.regs.rsi.toBitVec - 1#64 = 0#64 := by assumption
      have hia : y.a.length = i + 1 := by
        have : (s.regs.rsi.toBitVec - 1#64).toNat = (0#64).toNat := by rw [hz]
        rw [BitVec.toNat_sub, hsn] at this; simp at this; omega
      have hlast : outW y (i + 1) 0 = rowLoop y.a y.b y.a.length := by rw [hia]; simp only [outW, colLoop]
      xcut (.rowsDone y)
      · refine ⟨hy, ⟨hsp, hsaved, hdf, hkept, by omega, hb0, ?_, hcx, hfit, ha53, hb53, ho53⟩, ?_, hrS⟩
        · show s.regs.r8.toBitVec + 8#64 = _
          rw [hr8, hia, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
        · show X86WP.RdOK (s.regs.r8.toBitVec + 8#64 + s.regs.rcx.toBitVec * 8#64 - 8#64) 8
          refine X86WP.RdOK.within_wr hwO ?_
          have e : s.regs.r8.toBitVec + 8#64 + s.regs.rcx.toBitVec * 8#64 - 8#64 - s.regs.r8.toBitVec = s.regs.rcx.toBitVec * 8#64 := by bv_omega
          rw [e, BitVec.toNat_mul, hcn, BitVec.toNat_ofNat]
          omega
      · show m ⊨ _
        simp only [Mem1]
        rw [← hlast, ← e1, ← words_cell_set y.po s.regs.r8.toBitVec s.regs.rcx.toBitVec _ i hr8 hlen]
        xsep hm
      · show 0 < (y.a.length - i) * 2 ^ 55
        omega

omit [XHost] in
/-- `-8(%r8,%rcx,8)`: the word before `r8 + 8 rcx`. -/
theorem top_addr (a c : BitVec 64) : a + c * 8#64 + 18446744073709551608#64 = a - 8#64 + c * 8#64 := by bv_omega

omit [XHost] in
theorem top_addr' (a c : BitVec 64) : a - 8#64 + c * 8#64 = a + c * 8#64 - 8#64 := by bv_omega

theorem r_rowsDone {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.rowsDone y) := by
  xenter hk
  obtain ⟨hy, ⟨hsp, hsaved, hdf, hkept, ha0, hb0, hr8, hcx, hfit, ha53, hb53, ho53⟩, hrT, hrS⟩ := hpre
  have hcn : s.regs.rcx.toBitVec.toNat = y.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hq : s.regs.r8.toBitVec - 8#64 = y.po + BitVec.ofNat 64 (8 * (y.a.length - 1)) := by
    rw [hr8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen : y.a.length - 1 + s.regs.rcx.toBitVec.toNat < (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o).length := by
    rw [List.length_append, rowLoop_length]; omega
  have htopv : (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o).getD (y.a.length - 1 + s.regs.rcx.toBitVec.toNat) 0#64 =
      (rowLoop y.a y.b y.a.length).getD (y.a.length + y.b.length - 1) 0#64 := by
    rw [hcn, getD_append_left _ _ (by rw [rowLoop_length]; omega)]; congr 1; omega
  have hE : s.regs.r8.toBitVec - 8#64 + s.regs.rcx.toBitVec * 8#64 = s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 8#64 - 8#64 := top_addr' _ _
  simp only [Mem1]
  rw [words_cell y.po (s.regs.r8.toBitVec - 8#64) s.regs.rcx.toBitVec _ (y.a.length - 1) hq hlen, htopv]
  xrun hk
  refine X86WP.wpS_cmp (X86WP.RdM.mem (addr_of_eq X86WP.AddrEq.base_idx_disp ?mulEa)
    (X86WP.Heap.MemRd.of_pts64 (a := s.regs.r8.toBitVec - 8#64 + s.regs.rcx.toBitVec * 8#64)
      (v := (rowLoop y.a y.b y.a.length).getD (y.a.length + y.b.length - 1) 0#64) (F := ?mulF) ?mulPick)
    (by rw [hE]; exact hrT)) X86WP.OpRdM.imm ?mulK
  case mulEa =>
    show s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 8#64 + (-8 : Int64).toBitVec = _
    rw [show (-8 : Int64).toBitVec = 18446744073709551608#64 from rfl]
    exact top_addr _ _
  case mulPick => xent
  case mulK =>
    have back : ∀ m : DataMem, m ⊨ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (y.a.length + y.b.length)) ∗
        (((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b) ∗ (y.po ↦₆₄* (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o))) ∗ R) →
        m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
          (((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b) ∗ (y.po ↦₆₄* (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o))) ∗ R) := by
      intro m h
      rw [hsp, BitVec.add_sub_cancel]
      exact SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))) h
    have hrsp' : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp, BitVec.add_assoc]; rfl
    xrun hk
    ·
      rename_i htop
      xend
      refine ret_of hy (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o) hrsp' hdf hsaved hkept ?_ (back _ ?_)
      · show MulResult y (BitVec.ofNat 64 (y.a.length + y.b.length)) _
        refine result_top y hfit (by omega) (by omega) ?_
        simpa using htop
      · rw [words_cell y.po (s.regs.r8.toBitVec - 8#64) s.regs.rcx.toBitVec _ (y.a.length - 1) hq hlen, htopv]
        xsep hm
    ·
      rename_i htop
      xend
      refine ret_of hy (rowLoop y.a y.b y.a.length ++ List.drop (y.a.length + y.b.length) y.o) hrsp' hdf hsaved hkept ?_ (back _ ?_)
      · show MulResult y (BitVec.ofNat 64 (y.a.length + y.b.length) - 1#64) _
        exact result_dec y hfit (by omega) (by omega) (by omega) htop
      · rw [words_cell y.po (s.regs.r8.toBitVec - 8#64) s.regs.rcx.toBitVec _ (y.a.length - 1) hq hlen, htopv]
        xsep hm

theorem r_zeroRows4 {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.zeroRows4 y i) := by
  xenter hk
  obtain ⟨hy, hreg, hz, hzs, h11, h4, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩ := id hreg
  obtain ⟨hrA, hrB, hwO, hrS⟩ := id hacc
  have hrn : s.regs.r11.toBitVec.toNat + 4 = y.a.length - i := by
    have h := congrArg BitVec.toNat h11
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen : i + s.regs.r10.toBitVec.toNat + 4 ≤ y.a.length := by omega
  simp only [Mem1]
  rw [wordsRO_fourAt y.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec y.a i hdi hlen]
  have hz4 : y.a.getD (i + s.regs.r10.toBitVec.toNat) 0#64 ||| y.a.getD (i + s.regs.r10.toBitVec.toNat + 1) 0#64 ||| y.a.getD (i + s.regs.r10.toBitVec.toNat + 2) 0#64 |||
      y.a.getD (i + s.regs.r10.toBitVec.toNat + 3) 0#64 = 0#64 → Zeros y i (s.regs.r10.toBitVec + 4#64).toNat := by
    intro h p h1 h2
    rw [hi4] at h2
    obtain ⟨h, e3⟩ := or_zero h
    obtain ⟨h, e2⟩ := or_zero h
    obtain ⟨e0, e1⟩ := or_zero h
    by_cases c : p < i + s.regs.r10.toBitVec.toNat
    · exact hzs p h1 c
    · obtain h | h | h | h : p = i + s.regs.r10.toBitVec.toNat ∨ p = i + s.regs.r10.toBitVec.toNat + 1 ∨ p = i + s.regs.r10.toBitVec.toNat + 2 ∨ p = i + s.regs.r10.toBitVec.toNat + 3 := by omega
      all_goals rw [h]; assumption
  as_aux_lemma =>
    xrun hk
    ·
      xcut (.zeroPass y i)
      · exact ⟨hy, hreg, hz, hzs, by show s.regs.r10.toBitVec.toNat < _; omega, hacc⟩
      · simp only [Mem1]
        rw [wordsRO_fourAt y.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec y.a i hdi hlen]
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + 2 < (y.a.length - i) * 2 ^ 55 + 2 ^ 53 + _
        omega
    ·
      have h : BitVec.ult (s.regs.r10.toBitVec + 4#64) s.regs.r11.toBitVec = true := by assumption
      simp only [BitVec.ult, hi4, decide_eq_true_eq] at h
      xcut (.zeroRows4 y i)
      · exact ⟨hy, hreg, hz, hz4 (by assumption), h11, by show (s.regs.r10.toBitVec + 4#64).toNat + 4 < _; rw [hi4]; omega, hacc⟩
      · simp only [Mem1]
        rw [wordsRO_fourAt y.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec y.a i hdi hlen]
        xsep hm
      · show _ + (_ - (s.regs.r10.toBitVec + 4#64).toNat) < _
        rw [hi4]; omega
    ·
      xcut (.zeroPass y i)
      · exact ⟨hy, hreg, hz, hz4 (by assumption), by show (s.regs.r10.toBitVec + 4#64).toNat < _; rw [hi4]; exact h4, hacc⟩
      · simp only [Mem1]
        rw [wordsRO_fourAt y.pa s.regs.rdi.toBitVec s.regs.r10.toBitVec y.a i hdi hlen]
        xsep hm
      · show (y.a.length - i) * 2 ^ 55 + 2 < (y.a.length - i) * 2 ^ 55 + 2 ^ 53 + _
        omega

theorem r_zeroPass {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.zeroPass y i) := by
  xenter hk
  obtain ⟨hy, hreg, hz, hzs, h4, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩ := id hreg
  obtain ⟨hrA, hrB, hwO, hrS⟩ := id hacc
  obtain ⟨n, hn⟩ : ∃ n, s.regs.r10.toBitVec.toNat = n := ⟨_, rfl⟩
  rw [hn] at hzs h4
  have h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n := by rw [← hn]; simp
  have hin : i + n < y.a.length := by omega
  have hq : ∀ (p q : BitVec 64), q = p + BitVec.ofNat 64 (8 * i) → q + s.regs.r10.toBitVec * 8#64 = p + BitVec.ofNat 64 (8 * (i + n)) := by
    intro p q h
    rw [h, h10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hd8 : (s.regs.r10.toBitVec * 8#64).toNat = 8 * n := by rw [BitVec.toNat_mul, hn, BitVec.toNat_ofNat]; omega
  have hqa := hq _ _ hdi
  have hqo := hq _ _ hr8
  have hsn : s.regs.rsi.toBitVec - s.regs.r10.toBitVec = BitVec.ofNat 64 (y.a.length - (i + n)) := by
    rw [hsi, h10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hW : outW y (i + n) 0 = outW y i 0 := by simp only [outW, colLoop]; exact rowLoop_zero_rows (by omega) hzs
  have hrA' : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64) (8 * (y.a.length - (i + n))) := by
    refine hrA.within ?_
    rw [X86WP.bv_add_sub_cancel_left, hd8]; omega
  have hwO' : X86WP.WrOK (s.regs.r8.toBitVec + s.regs.r10.toBitVec * 8#64) (8 * (y.o.length - (i + n))) := by
    refine hwO.within ?_
    rw [X86WP.bv_add_sub_cancel_left, hd8]; omega
  have hr0 : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64) 8 := by
    refine hrA.within ?_
    rw [X86WP.bv_add_sub_cancel_left, hd8]; omega
  simp only [Mem1]
  rw [wordsRO_cell0 y.pa (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64) y.a (i + n) hqa hin]
  xrun hk
  ·
    have hne : (y.a.getD (i + n) 0#64 == 0#64) = false := by assumption
    have hn0 : n ≠ 0 := fun e => by rw [e, Nat.add_zero, hz] at hne; simp at hne
    xcut (.row y (i + n))
    · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hin, hb0, hqa, hsn, hqo, hr9, hcx, hfit, ha53, hb53, ho53⟩, hrA', hrB, hwO', hrS⟩
    · simp only [Mem1]
      rw [hW, wordsRO_cell0 y.pa (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64) y.a (i + n) hqa hin]
      xsep hm
    · show (y.a.length - (i + n)) * 2 ^ 55 + 2 ^ 54 + 2 < (y.a.length - i) * 2 ^ 55 + 2
      omega
  ·
    xcut (.zeroRow y (i + n))
    · exact ⟨hy, ⟨hsp, hsaved, hdf, hkept, hin, hb0, hqa, hsn, hqo, hr9, hcx, hfit, ha53, hb53, ho53⟩, by assumption, hrA', hrB, hwO', hrS⟩
    · simp only [Mem1]
      rw [hW, wordsRO_cell0 y.pa (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64) y.a (i + n) hqa hin]
      xsep hm
    · show (y.a.length - (i + n)) * 2 ^ 55 + 1 < (y.a.length - i) * 2 ^ 55 + 2
      omega

theorem r_zeroRow {k : Nat} (hk : XInfixAt code k) (x : MulArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (y : MulArgs) (i : Nat) :
    (cuts x R ra t).Region (natMulC.Outcome 8 x R ra t) (.zeroRow y i) := by
  xenter hk
  obtain ⟨hy, hreg, hz, hacc⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hi, hb0, hdi, hsi, hr8, hr9, hcx, hfit, ha53, hb53, ho53⟩ := id hreg
  obtain ⟨hrA, hrB, hwO, hrS⟩ := id hacc
  have hsn : s.regs.rsi.toBitVec.toNat = y.a.length - i := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = y.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hW : outW y (i + 1) 0 = outW y i 0 := by simp only [outW, colLoop]; exact rowLoop_zero_row hi hz
  xrun hk
  ·
    have hz1 : (s.regs.rsi.toBitVec - 1#64 == 0#64) = false := by assumption
    have hi1 : i + 1 < y.a.length := by
      have : s.regs.rsi.toBitVec - 1#64 ≠ 0#64 := by simpa using hz1
      have h2 : (s.regs.rsi.toBitVec - 1#64).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simp [h]))
      simp only [BitVec.toNat_sub, hsn, BitVec.toNat_ofNat] at h2; omega
    xcut (.row y (i + 1))
    · refine ⟨hy, ⟨hsp, hsaved, hdf, hkept, hi1, hb0, ?_, ?_, ?_, hr9, hcx, hfit,
        ha53, hb53, ho53⟩, ?_, hrB, ?_, hrS⟩
      · show s.regs.rdi.toBitVec + 8#64 = _
        rw [hdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
      · show s.regs.rsi.toBitVec - 1#64 = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hsn, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
      · show s.regs.r8.toBitVec + 8#64 = _
        rw [hr8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
      · show X86WP.RdOK (s.regs.rdi.toBitVec + 8#64) _
        refine hrA.within ?_
        rw [X86WP.bv_add_sub_cancel_left]; show 8 + _ ≤ _; omega
      · show X86WP.WrOK (s.regs.r8.toBitVec + 8#64) _
        refine hwO.within ?_
        rw [X86WP.bv_add_sub_cancel_left]; show 8 + _ ≤ _; omega
    · show m ⊨ Mem1 y R ra _ (outW y (i + 1) 0)
      rw [hW]; exact hm
    · show (y.a.length - (i + 1)) * 2 ^ 55 + 2 ^ 54 + 2 < (y.a.length - i) * 2 ^ 55 + 1
      omega
  ·
    have hz1 : s.regs.rsi.toBitVec - 1#64 = 0#64 := by assumption
    have hia : y.a.length = i + 1 := by
      have : (s.regs.rsi.toBitVec - 1#64).toNat = (0#64).toNat := by rw [hz1]
      rw [BitVec.toNat_sub, hsn] at this; simp at this; omega
    have hlast : rowLoop y.a y.b y.a.length = outW y i 0 := by rw [← hW, hia]; simp only [outW, colLoop]
    xcut (.rowsDone y)
    · refine ⟨hy, ⟨hsp, hsaved, hdf, hkept, by omega, hb0, ?_, hcx, hfit, ha53, hb53, ho53⟩, ?_, hrS⟩
      · show s.regs.r8.toBitVec + 8#64 = _
        rw [hr8, hia, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
      · show X86WP.RdOK (s.regs.r8.toBitVec + 8#64 + s.regs.rcx.toBitVec * 8#64 - 8#64) 8
        refine X86WP.RdOK.within_wr hwO ?_
        have e : s.regs.r8.toBitVec + 8#64 + s.regs.rcx.toBitVec * 8#64 - 8#64 - s.regs.r8.toBitVec = s.regs.rcx.toBitVec * 8#64 := by bv_omega
        rw [e, BitVec.toNat_mul, hcn, BitVec.toNat_ofNat]
        omega
    · show m ⊨ Mem1 y R ra _ (rowLoop y.a y.b y.a.length)
      rw [hlast]; exact hm
    · show 0 < (y.a.length - i) * 2 ^ 55 + 1
      omega

/-- **`nat_mul` meets its contract** on every host that holds its code, at every placement `k`, with the stack
reservation 8 (the one `pushq`): the composition of the regions. -/
theorem nat_mul_meets_code {k : Nat} (hk : XInfixAt code k) :
    natMulC.Meets 8 (Kraken.Labels.label! "nat_mul") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .count => r_count hk x R ra t
      | .countA4 => r_countA4 hk x R ra t
      | .countA => r_countA hk x R ra t
      | .countB4 => r_countB4 hk x R ra t
      | .countB => r_countB hk x R ra t
      | .ordered y => r_ordered hk x R ra t y
      | .clear4 y => r_clear4 hk x R ra t y
      | .clear y => r_clear hk x R ra t y
      | .row y i => r_row hk x R ra t y i
      | .col y i => r_col hk x R ra t y i
      | .col4 y i => r_col4 hk x R ra t y i
      | .colDone y i => r_colDone hk x R ra t y i
      | .rowsDone y => r_rowsDone hk x R ra t y
      | .zeroRows4 y i => r_zeroRows4 hk x R ra t y i
      | .zeroPass y i => r_zeroPass hk x R ra t y i
      | .zeroRow y i => r_zeroRow hk x R ra t y i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.Nat.Mul
