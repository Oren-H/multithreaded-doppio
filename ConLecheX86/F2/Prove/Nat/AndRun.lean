import ConLecheX86.Prove.Nat.And
import ConLecheX86.F2.Prove.Nat.FourBits
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Nat.AndRun

open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.And ConLecheX86.F2.Pilot ConLecheX86.F2.Prove.Nat.FourBits
open X86WP (XHost XInfixAt)

/-! ## The code -/

/-- `nat_and:` (3 instructions). -/
def b0 : Program := ⸨prog|
nat_and:
  cmpq %rcx, %rsi
  jbe nat_and__min
  movq %rcx, %rsi⸩

/-- `nat_and__min:` (5 instructions). -/
def b1 : Program := ⸨prog|
nat_and__min:
  cmpq %rsi, %r9
  jb nat_and__nofit
  xorl %r10d, %r10d
  subq $3, %rsi
  jbe nat_and__short⸩

/-- `nat_and__four:` (15 instructions). -/
def b2 : Program := ⸨prog|
nat_and__four:
  movq (%rdi,%r10,8), %rax
  andq (%rdx,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  movq 8(%rdi,%r10,8), %rax
  andq 8(%rdx,%r10,8), %rax
  movq %rax, 8(%r8,%r10,8)
  movq 16(%rdi,%r10,8), %rax
  andq 16(%rdx,%r10,8), %rax
  movq %rax, 16(%r8,%r10,8)
  movq 24(%rdi,%r10,8), %rax
  andq 24(%rdx,%r10,8), %rax
  movq %rax, 24(%r8,%r10,8)
  addq $4, %r10
  cmpq %rsi, %r10
  jb nat_and__four⸩

/-- `nat_and__short:` (1 instruction). -/
def b3 : Program := ⸨prog|
nat_and__short:
  addq $3, %rsi⸩

/-- `nat_and__loop:` (7 instructions). -/
def b4 : Program := ⸨prog|
nat_and__loop:
  cmpq %rsi, %r10
  jae nat_and__end
  movq (%rdi,%r10,8), %rax
  andq (%rdx,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  incq %r10
  jmp nat_and__loop⸩

/-- `nat_and__end:` (1 instruction). -/
def b5 : Program := ⸨prog|
nat_and__end:
  movq %rsi, %rax⸩

/-- `nat_and__strip:` (6 instructions). -/
def b6 : Program := ⸨prog|
nat_and__strip:
  testq %rax, %rax
  je nat_and__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_and__done
  decq %rax
  jmp nat_and__strip⸩

/-- `nat_and__done:` (1 instruction). -/
def b7 : Program := ⸨prog|
nat_and__done:
  retq⸩

/-- `nat_and__nofit:` (2 instructions). -/
def b8 : Program := ⸨prog|
nat_and__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-! ## The cut table -/

inductive Cut | entry | min | four | loop | strip

/-! ## The words written -/

/-- The out buffer behind `i` words. -/
def Out (x : Args) (i : Nat) : List (BitVec 64) := opLoop andW x.a x.b i ++ x.o.drop i

theorem word_eq (A B : List (BitVec 64)) (j : Nat) : A.getD j 0#64 &&& B.getD j 0#64 = opW andW A B j := rfl

/-- Four words written behind `i`. -/
theorem out_four (x : Args) {r j : BitVec 64} (h : j.toNat + 4 ≤ x.o.length) :
    (r ↦₆₄* Out x (j.toNat + 4)) = (r ↦₆₄* opLoop andW x.a x.b j.toNat) ∗ ((r + j * 8#64) ↦₆₄ opW andW x.a x.b j.toNat) ∗
      ((r + j * 8#64 + 8#64) ↦₆₄ opW andW x.a x.b (j.toNat + 1)) ∗ ((r + j * 8#64 + 16#64) ↦₆₄ opW andW x.a x.b (j.toNat + 2)) ∗
      ((r + j * 8#64 + 24#64) ↦₆₄ opW andW x.a x.b (j.toNat + 3)) ∗ ((r + j * 8#64 + 32#64) ↦₆₄* x.o.drop (j.toNat + 4)) := by
  have hl := opLoop_length andW x.a x.b j.toNat
  have hn := front_length andW x.a x.b x.o h
  rw [words_four r j (Out x (j.toNat + 4)) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [opLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]

/-- The four cells before the write. -/
theorem old_four (x : Args) {r j : BitVec 64} (h : j.toNat + 4 ≤ x.o.length) :
    ∃ v0 v1 v2 v3, (r ↦₆₄* Out x j.toNat) = (r ↦₆₄* opLoop andW x.a x.b j.toNat) ∗ ((r + j * 8#64) ↦₆₄ v0) ∗ ((r + j * 8#64 + 8#64) ↦₆₄ v1) ∗
      ((r + j * 8#64 + 16#64) ↦₆₄ v2) ∗ ((r + j * 8#64 + 24#64) ↦₆₄ v3) ∗ ((r + j * 8#64 + 32#64) ↦₆₄* x.o.drop (j.toNat + 4)) := by
  have hl := opLoop_length andW x.a x.b j.toNat
  have hn := front_length andW x.a x.b x.o (show j.toNat ≤ x.o.length by omega)
  refine ⟨(Out x j.toNat).getD j.toNat 0#64, (Out x j.toNat).getD (j.toNat + 1) 0#64, (Out x j.toNat).getD (j.toNat + 2) 0#64, (Out x j.toNat).getD (j.toNat + 3) 0#64, ?_⟩
  rw [words_four r j (Out x j.toNat) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [out_take _ _ hl, old_drop4 hl]

/-- One word written behind `i`. -/
theorem out_one (x : Args) {r j : BitVec 64} (h : j.toNat < x.o.length) :
    (r ↦₆₄* Out x (j.toNat + 1)) = (r ↦₆₄* opLoop andW x.a x.b j.toNat) ∗ ((r + j * 8#64) ↦₆₄ opW andW x.a x.b j.toNat) ∗
      ((r + j * 8#64 + 8#64) ↦₆₄* x.o.drop (j.toNat + 1)) := by
  have hl := opLoop_length andW x.a x.b j.toNat
  have hn := front_length andW x.a x.b x.o (show j.toNat + 1 ≤ x.o.length by omega)
  rw [ConLecheX86.WordArrays.words_splitB r j (Out x (j.toNat + 1)) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [opLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]

theorem old_one (x : Args) {r j : BitVec 64} (h : j.toNat < x.o.length) :
    ∃ v0, (r ↦₆₄* Out x j.toNat) = (r ↦₆₄* opLoop andW x.a x.b j.toNat) ∗ ((r + j * 8#64) ↦₆₄ v0) ∗ ((r + j * 8#64 + 8#64) ↦₆₄* x.o.drop (j.toNat + 1)) := by
  have hl := opLoop_length andW x.a x.b j.toNat
  have hn := front_length andW x.a x.b x.o (show j.toNat ≤ x.o.length by omega)
  refine ⟨(Out x j.toNat).getD j.toNat 0#64, ?_⟩
  rw [ConLecheX86.WordArrays.words_splitB r j (Out x j.toNat) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [out_take _ _ hl, out_drop _ _ hl]

variable [XHost]

/-- The buffers at their registers. -/
def Buf (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧ s.regs.r8.toBitVec = x.po ∧
  x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧ Acc x s

/-- The return cell and the arrays at the registers' addresses, `W` the out buffer's words. -/
def Mem (x : Args) (R : SepProp) (ra : Int64) (W : List (BitVec 64)) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 0 ∗
    (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b) ∗ (s.regs.r8.toBitVec ↦₆₄* W)) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_and"
    | .min => "nat_and__min"
    | .four => "nat_and__four"
    | .loop => "nat_and__loop"
    | .strip => "nat_and__strip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natAndC.args x s ∧ natAndC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .min => fun s => Buf x t s ∧ s.regs.rsi.toBitVec.toNat = x.n ∧ s.regs.r9.toBitVec.toNat = x.o.length
    | .four => fun s => Buf x t s ∧ x.n ≤ x.o.length ∧ s.regs.rsi.toBitVec.toNat = x.n - 3 ∧ s.regs.r10.toBitVec.toNat + 4 ≤ x.n
    | .loop => fun s => Buf x t s ∧ x.n ≤ x.o.length ∧ s.regs.rsi.toBitVec.toNat = x.n ∧ s.regs.r10.toBitVec.toNat ≤ x.n
    | .strip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r8.toBitVec = x.po ∧ x.n ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.rax.toBitVec.toNat ≤ x.n ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.n → x.W.getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natAndC.pre x t.noMem ∗ R))
    | .min => fun s => SepProp.Satisfies (Mem x R ra x.o s)
    | .four | .loop => fun s => SepProp.Satisfies (Mem x R ra (Out x s.regs.r10.toBitVec.toNat) s)
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (s.regs.r8.toBitVec ↦₆₄* x.W)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .min => fun _ => 2 ^ 63
    | .four => fun s => 2 ^ 60 + 2 * (x.n - s.regs.r10.toBitVec.toNat) + 1
    | .loop => fun s => 2 ^ 60 + 2 * (x.n - s.regs.r10.toBitVec.toNat)
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-- Another state with the same words of the buffers' registers. -/
theorem Buf.keep {x : Args} {t s s' : MachineData} (h : Buf x t s) (a : s'.regs.rsp = s.regs.rsp) (b : Kraken.X64.SysV.SavedRegs s s') (c : s'.df = s.df)
    (d : Kept s s') (e : s'.regs.rdi = s.regs.rdi) (f : s'.regs.rdx = s.regs.rdx) (g : s'.regs.r8 = s.regs.r8) : Buf x t s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14, h15, h16⟩ := h
  exact ⟨a.trans h1, ⟨b.1.trans h2.1, b.2.1.trans h2.2.1, b.2.2.1.trans h2.2.2.1, b.2.2.2.1.trans h2.2.2.2.1, b.2.2.2.2.1.trans h2.2.2.2.2.1, b.2.2.2.2.2.trans h2.2.2.2.2.2⟩,
    c.trans h3, ⟨d.1.trans h4.1, d.2.1.trans h4.2.1, d.2.2.1.trans h4.2.2.1, d.2.2.2.trans h4.2.2.2⟩, by rw [e]; exact h5, by rw [f]; exact h6, by rw [g]; exact h7, h8, h9, h10,
    by rw [e]; exact h13, by rw [f]; exact h14, by rw [g]; exact h15, by rw [a]; exact h16⟩

omit [XHost] in
/-- No longer than either input. -/
theorem n_le (x : Args) : x.n ≤ x.a.length ∧ x.n ≤ x.b.length := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- `nat_and__strip`: a zero word at the top is taken off. -/
theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .strip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, hrn, hwO, hrS, hz⟩ := hpre
  have hWl : x.W.length = x.o.length := by
    rw [Args.W, List.length_append, List.length_drop, opLoop_length]; omega
  xrun hk
  ·
    rename_i hne
    have h0 : 0 < s.regs.rax.toBitVec.toNat := by
      have h1 : s.regs.rax.toBitVec ≠ 0#64 := by simpa using hne
      have h2 : s.regs.rax.toBitVec.toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    rw [words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega)]
    xrun hk
    ·
      rename_i h00
      have hdec : (s.regs.rax.toBitVec - 1#64).toNat = s.regs.rax.toBitVec.toNat - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      xcut .strip
      · refine ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, by rw [hdec]; omega, hwO, hrS, ?_⟩
        rw [hdec]
        exact strip_step x.W h0 hz h00
      · rw [words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega)]
        exact hm
      · rw [hdec]; omega
    ·
      rename_i hnz
      have hnz' : x.W.getD (s.regs.rax.toBitVec.toNat - 1) 0#64 ≠ 0#64 := by simpa using hnz
      xend
      rw [← words_splitTop _ s.regs.rax.toBitVec x.W h0 (by omega), hr8, hsp] at hm
      refine and_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      exact result_strip x _ hrn hno hz (Or.inr hnz')
  ·
    rename_i hz0
    have h0 : s.regs.rax.toBitVec.toNat = 0 := by rw [hz0]; rfl
    xend
    rw [hr8, hsp] at hm
    refine and_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact result_strip x _ hrn hno hz (Or.inl h0)

set_option maxHeartbeats 4000000 in
/-- `nat_and__four`: four words. -/
theorem r_four {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .four := by
  xenter hk
  obtain ⟨hO, hno, hsi, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hA53, hB53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  obtain ⟨hna, hnb⟩ := n_le x
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := inc4 (by omega)
  have hs3 : (s.regs.rsi.toBitVec + 3#64).toNat = x.n := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨v0, v1, v2, v3, hold⟩ := old_four x (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r10.toBitVec x.a (by omega), wordsRO_four _ s.regs.r10.toBitVec x.b (by omega), hold]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hi4, hsi] at hlt
    xcut .four
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hno, hsi, by rw [hi4]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec x.a (by omega), wordsRO_four _ s.regs.r10.toBitVec x.b (by omega), out_four x (by omega)]
      xsep hm
    · rw [hi4]; omega
  ·
    xcut .loop
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hno, hs3, by rw [hi4]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec x.a (by omega), wordsRO_four _ s.regs.r10.toBitVec x.b (by omega), out_four x (by omega)]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_and__loop`: one word, or the end. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hO, hno, hsi, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hA53, hB53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  obtain ⟨hna, hnb⟩ := n_le x
  simp only [Mem]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hsi] at hlt
    have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc1 (by omega)
    obtain ⟨v0, hold⟩ := old_one x (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a (by omega), ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b (by omega), hold]
    xrun hk
    xcut .loop
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hno, hsi, by rw [hi1]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.a (by omega), ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec x.b (by omega),
        out_one x (by omega)]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge := ult_ge hge
    rw [hsi] at hge
    have hn : s.regs.r10.toBitVec.toNat = x.n := by omega
    xcut .strip
    · exact ⟨hsp, hsaved, hdf, hkept, hr8, hno, ho, by show s.regs.rsi.toBitVec.toNat ≤ x.n; omega, hwO, hrS,
        fun j h1 h2 => absurd h2 (by have h1 : s.regs.rsi.toBitVec.toNat ≤ j := h1; omega)⟩
    · unfold Out at hm
      rw [hdi, hdx, hn] at hm
      unfold Args.W
      simpa only [BitVec.sub_zero] using hm
    · show s.regs.rsi.toBitVec.toNat < _; omega

set_option maxHeartbeats 4000000 in
/-- `nat_and__min`: is there room, and how many words? -/
theorem r_min {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .min := by
  xenter hk
  obtain ⟨hO, hsi, h9⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hA53, hB53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have h0 : Out x 0 = x.o := rfl
  simp only [Mem]
  xrun hk
  ·
    rename_i hfit _ h3
    have hfit := ult_ge hfit
    have h3 := ult_lt h3
    rw [h9, hsi] at hfit
    rw [show (3#64).toNat = 3 from rfl, hsi] at h3
    xcut .four
    · refine ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hfit, by rw [sub3 (by omega), hsi], ?_⟩
      show 0 + 4 ≤ _; omega
    · simp only [Mem]
      rw [h0]
      exact hm
    · show 2 ^ 60 + 2 * (x.n - 0) + 1 < 2 ^ 63
      have := (n_le x).1; omega
  ·
    rename_i hfit
    have hfit := ult_lt hfit
    rw [h9, hsi] at hfit
    xend
    rw [hdi, hdx, hr8, hsp] at hm
    exact and_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_nofit x hfit) hm
  ·
    rename_i hfit _ h3
    have hfit := ult_ge hfit
    rw [h9, hsi] at hfit
    xcut .loop
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, hfit, hsi, Nat.zero_le _⟩
    · simp only [Mem]
      rw [h0]
      exact hm
    · show 2 ^ 60 + 2 * (x.n - 0) < 2 ^ 63
      have := (n_le x).1; omega

set_option maxHeartbeats 4000000 in
/-- The entry: the shorter length. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natAndC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53⟩, ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  have ea : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact ofNat_lt (by omega)
  have eb : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx]; exact ofNat_lt (by omega)
  have eo : s.regs.r9.toBitVec.toNat = x.o.length := by rw [hr9]; exact ofNat_lt (by omega)
  have hO : Buf x t s := ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, ha53, hb53, ho53, hrA, hrB, hwO, hrS⟩
  simp only [natAndC] at hmem
  xrun hk
  ·
    rename_i h
    have h := ult_ge h
    rw [ea, eb] at h
    xcut .min
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, ea.trans (Nat.min_eq_left h).symm, eo⟩
    · simp only [Mem]
      simp only [natAndC] at hm
      rw [hdi, hdx, hr8]
      xsep hm
  ·
    rename_i h
    have h := ult_lt h
    rw [ea, eb] at h
    xcut .min
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl, eb.trans (Nat.min_eq_right (Nat.le_of_lt h)).symm, eo⟩
    · simp only [Mem]
      simp only [natAndC] at hm
      rw [hdi, hdx, hr8]
      xsep hm

/-- **`nat_and` meets its contract**, its code placed anywhere. -/
theorem nat_and_meets_code {k : Nat} (hk : XInfixAt code k) : natAndC.Meets 0 (Kraken.Labels.label! "nat_and") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .min => r_min hk x R ra t
      | .four => r_four hk x R ra t
      | .loop => r_loop hk x R ra t
      | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Nat.AndRun
