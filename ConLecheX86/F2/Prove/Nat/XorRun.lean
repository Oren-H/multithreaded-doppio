import ConLecheX86.Prove.Nat.Xor
import ConLecheX86.F2.Prove.Nat.FourBits
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Nat.XorRun

open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Prove.Nat.Xor ConLecheX86.F2.Pilot ConLecheX86.F2.Prove.Nat.FourBits
open X86WP (XHost XInfixAt)

/-! ## The code -/

/-- `nat_xor:` (8 instructions). -/
def b0 : Program := ⸨prog|
nat_xor:
  cmpq %rcx, %rsi
  jae nat_xor__ordered
  movq %rdi, %rax
  movq %rdx, %rdi
  movq %rax, %rdx
  movq %rsi, %rax
  movq %rcx, %rsi
  movq %rax, %rcx⸩

/-- `nat_xor__ordered:` (6 instructions). -/
def b1 : Program := ⸨prog|
nat_xor__ordered:
  cmpq %rsi, %r9
  jb nat_xor__nofit
  xorl %r10d, %r10d
  movq %rcx, %r11
  subq $3, %r11
  jbe nat_xor__one⸩

/-- `nat_xor__four:` (15 instructions). -/
def b2 : Program := ⸨prog|
nat_xor__four:
  movq (%rdx,%r10,8), %rax
  xorq (%rdi,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  movq 8(%rdx,%r10,8), %rax
  xorq 8(%rdi,%r10,8), %rax
  movq %rax, 8(%r8,%r10,8)
  movq 16(%rdx,%r10,8), %rax
  xorq 16(%rdi,%r10,8), %rax
  movq %rax, 16(%r8,%r10,8)
  movq 24(%rdx,%r10,8), %rax
  xorq 24(%rdi,%r10,8), %rax
  movq %rax, 24(%r8,%r10,8)
  addq $4, %r10
  cmpq %r11, %r10
  jb nat_xor__four⸩

/-- `nat_xor__one:` (7 instructions). -/
def b3 : Program := ⸨prog|
nat_xor__one:
  cmpq %rcx, %r10
  jae nat_xor__rest
  movq (%rdx,%r10,8), %rax
  xorq (%rdi,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  incq %r10
  jmp nat_xor__one⸩

/-- `nat_xor__rest:` (4 instructions). -/
def b4 : Program := ⸨prog|
nat_xor__rest:
  leaq 4(%r10), %rax
  cmpq %rax, %rsi
  jb nat_xor__tail
  leaq -3(%rsi), %r11⸩

/-- `nat_xor__tail_four:` (11 instructions). -/
def b5 : Program := ⸨prog|
nat_xor__tail_four:
  movq (%rdi,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  movq 8(%rdi,%r10,8), %rax
  movq %rax, 8(%r8,%r10,8)
  movq 16(%rdi,%r10,8), %rax
  movq %rax, 16(%r8,%r10,8)
  movq 24(%rdi,%r10,8), %rax
  movq %rax, 24(%r8,%r10,8)
  addq $4, %r10
  cmpq %r11, %r10
  jb nat_xor__tail_four⸩

/-- `nat_xor__tail:` (6 instructions). -/
def b6 : Program := ⸨prog|
nat_xor__tail:
  cmpq %rsi, %r10
  jae nat_xor__end
  movq (%rdi,%r10,8), %rax
  movq %rax, (%r8,%r10,8)
  incq %r10
  jmp nat_xor__tail⸩

/-- `nat_xor__end:` (1 instruction). -/
def b7 : Program := ⸨prog|
nat_xor__end:
  movq %rsi, %rax⸩

/-- `nat_xor__strip:` (6 instructions). -/
def b8 : Program := ⸨prog|
nat_xor__strip:
  testq %rax, %rax
  je nat_xor__done
  cmpq $0, -8(%r8,%rax,8)
  jne nat_xor__done
  decq %rax
  jmp nat_xor__strip⸩

/-- `nat_xor__done:` (1 instruction). -/
def b9 : Program := ⸨prog|
nat_xor__done:
  retq⸩

/-- `nat_xor__nofit:` (2 instructions). -/
def b10 : Program := ⸨prog|
nat_xor__nofit:
  movq $-1, %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

/-! ## The cut table -/

inductive Cut | entry | ord (sw : Bool) | four (sw : Bool) | one (sw : Bool) | tail4 (sw : Bool) | tail (sw : Bool) | strip

/-! ## The words written -/

/-- The out buffer behind `i` words. -/
def Out (x : Args) (sw : Bool) (i : Nat) : List (BitVec 64) := opLoop xorW (x.A sw) (x.B sw) i ++ x.o.drop i

theorem word_eq (A B : List (BitVec 64)) (j : Nat) : B.getD j 0#64 ^^^ A.getD j 0#64 = opW xorW A B j := BitVec.xor_comm _ _

theorem zero_right (u : BitVec 64) : xorW u 0#64 = u := BitVec.xor_zero

/-- Four words written behind `i`. -/
theorem out_four (x : Args) (sw : Bool) {r j : BitVec 64} (h : j.toNat + 4 ≤ x.o.length) :
    (r ↦₆₄* Out x sw (j.toNat + 4)) = (r ↦₆₄* opLoop xorW (x.A sw) (x.B sw) j.toNat) ∗ ((r + j * 8#64) ↦₆₄ opW xorW (x.A sw) (x.B sw) j.toNat) ∗
      ((r + j * 8#64 + 8#64) ↦₆₄ opW xorW (x.A sw) (x.B sw) (j.toNat + 1)) ∗ ((r + j * 8#64 + 16#64) ↦₆₄ opW xorW (x.A sw) (x.B sw) (j.toNat + 2)) ∗
      ((r + j * 8#64 + 24#64) ↦₆₄ opW xorW (x.A sw) (x.B sw) (j.toNat + 3)) ∗ ((r + j * 8#64 + 32#64) ↦₆₄* x.o.drop (j.toNat + 4)) := by
  have hl := opLoop_length xorW (x.A sw) (x.B sw) j.toNat
  have hn := front_length xorW (x.A sw) (x.B sw) x.o h
  rw [words_four r j (Out x sw (j.toNat + 4)) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [opLoop_four, four_take hl, (four_get hl).1, (four_get hl).2.1, (four_get hl).2.2.1, (four_get hl).2.2.2, four_drop hl]

/-- The four cells before the write. -/
theorem old_four (x : Args) (sw : Bool) {r j : BitVec 64} (h : j.toNat + 4 ≤ x.o.length) :
    ∃ v0 v1 v2 v3, (r ↦₆₄* Out x sw j.toNat) = (r ↦₆₄* opLoop xorW (x.A sw) (x.B sw) j.toNat) ∗ ((r + j * 8#64) ↦₆₄ v0) ∗ ((r + j * 8#64 + 8#64) ↦₆₄ v1) ∗
      ((r + j * 8#64 + 16#64) ↦₆₄ v2) ∗ ((r + j * 8#64 + 24#64) ↦₆₄ v3) ∗ ((r + j * 8#64 + 32#64) ↦₆₄* x.o.drop (j.toNat + 4)) := by
  have hl := opLoop_length xorW (x.A sw) (x.B sw) j.toNat
  have hn := front_length xorW (x.A sw) (x.B sw) x.o (show j.toNat ≤ x.o.length by omega)
  refine ⟨(Out x sw j.toNat).getD j.toNat 0#64, (Out x sw j.toNat).getD (j.toNat + 1) 0#64, (Out x sw j.toNat).getD (j.toNat + 2) 0#64, (Out x sw j.toNat).getD (j.toNat + 3) 0#64, ?_⟩
  rw [words_four r j (Out x sw j.toNat) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [out_take _ _ hl, old_drop4 hl]

/-- One word written behind `i`. -/
theorem out_one (x : Args) (sw : Bool) {r j : BitVec 64} (h : j.toNat < x.o.length) :
    (r ↦₆₄* Out x sw (j.toNat + 1)) = (r ↦₆₄* opLoop xorW (x.A sw) (x.B sw) j.toNat) ∗ ((r + j * 8#64) ↦₆₄ opW xorW (x.A sw) (x.B sw) j.toNat) ∗
      ((r + j * 8#64 + 8#64) ↦₆₄* x.o.drop (j.toNat + 1)) := by
  have hl := opLoop_length xorW (x.A sw) (x.B sw) j.toNat
  have hn := front_length xorW (x.A sw) (x.B sw) x.o (show j.toNat + 1 ≤ x.o.length by omega)
  rw [ConLecheX86.WordArrays.words_splitB r j (Out x sw (j.toNat + 1)) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [opLoop_one, new_take _ _ _ hl, new_getD _ _ _ hl, new_drop _ _ _ hl]

theorem old_one (x : Args) (sw : Bool) {r j : BitVec 64} (h : j.toNat < x.o.length) :
    ∃ v0, (r ↦₆₄* Out x sw j.toNat) = (r ↦₆₄* opLoop xorW (x.A sw) (x.B sw) j.toNat) ∗ ((r + j * 8#64) ↦₆₄ v0) ∗ ((r + j * 8#64 + 8#64) ↦₆₄* x.o.drop (j.toNat + 1)) := by
  have hl := opLoop_length xorW (x.A sw) (x.B sw) j.toNat
  have hn := front_length xorW (x.A sw) (x.B sw) x.o (show j.toNat ≤ x.o.length by omega)
  refine ⟨(Out x sw j.toNat).getD j.toNat 0#64, ?_⟩
  rw [ConLecheX86.WordArrays.words_splitB r j (Out x sw j.toNat) (by unfold Out; rw [hn]; exact h)]
  unfold Out
  rw [out_take _ _ hl, out_drop _ _ hl]

variable [XHost]

/-- The buffers in the loop's order, `A` the longer one; the output has not been asked for its room. -/
def Ord (x : Args) (t : MachineData) (sw : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pA sw ∧ s.regs.rdx.toBitVec = x.pB sw ∧ s.regs.r8.toBitVec = x.po ∧
  s.regs.rsi.toBitVec.toNat = (x.A sw).length ∧ s.regs.rcx.toBitVec.toNat = (x.B sw).length ∧
  (x.B sw).length ≤ (x.A sw).length ∧ (x.A sw).length < 2 ^ 53 ∧ x.o.length < 2 ^ 53 ∧ Acc x sw s

/-- The return cell and the arrays at the registers' addresses, `W` the out buffer's words. -/
def Mem (x : Args) (R : SepProp) (ra : Int64) (sw : Bool) (W : List (BitVec 64)) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 0 ∗
    (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.A sw) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.B sw) ∗ (s.regs.r8.toBitVec ↦₆₄* W)) ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_xor"
    | .ord _ => "nat_xor__ordered"
    | .four _ => "nat_xor__four"
    | .one _ => "nat_xor__one"
    | .tail4 _ => "nat_xor__tail_four"
    | .tail _ => "nat_xor__tail"
    | .strip => "nat_xor__strip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natXorC.args x s ∧ natXorC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .ord sw => fun s => Ord x t sw s ∧ s.regs.r9.toBitVec.toNat = x.o.length
    | .four sw => fun s => Ord x t sw s ∧ (x.A sw).length ≤ x.o.length ∧ s.regs.r11.toBitVec.toNat = (x.B sw).length - 3 ∧ s.regs.r10.toBitVec.toNat + 4 ≤ (x.B sw).length
    | .one sw => fun s => Ord x t sw s ∧ (x.A sw).length ≤ x.o.length ∧ s.regs.r10.toBitVec.toNat ≤ (x.B sw).length
    | .tail4 sw => fun s => Ord x t sw s ∧ (x.A sw).length ≤ x.o.length ∧ s.regs.r11.toBitVec.toNat = (x.A sw).length - 3 ∧ (x.B sw).length ≤ s.regs.r10.toBitVec.toNat ∧
        s.regs.r10.toBitVec.toNat + 4 ≤ (x.A sw).length
    | .tail sw => fun s => Ord x t sw s ∧ (x.A sw).length ≤ x.o.length ∧ (x.B sw).length ≤ s.regs.r10.toBitVec.toNat ∧ s.regs.r10.toBitVec.toNat ≤ (x.A sw).length
    | .strip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.r8.toBitVec = x.po ∧ x.n ≤ x.o.length ∧ x.o.length < 2 ^ 53 ∧
        s.regs.rax.toBitVec.toNat ≤ x.n ∧
        X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
        ∀ j, s.regs.rax.toBitVec.toNat ≤ j → j < x.n → x.W.getD j 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natXorC.pre x t.noMem ∗ R))
    | .ord sw => fun s => SepProp.Satisfies (Mem x R ra sw x.o s)
    | .four sw | .one sw | .tail4 sw | .tail sw => fun s => SepProp.Satisfies (Mem x R ra sw (Out x sw s.regs.r10.toBitVec.toNat) s)
    | .strip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (s.regs.r8.toBitVec ↦₆₄* x.W)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .ord _ => fun _ => 2 ^ 63
    | .four sw => fun s => 2 ^ 60 + 4 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 3
    | .one sw => fun s => 2 ^ 60 + 4 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 2
    | .tail4 sw => fun s => 2 ^ 60 + 4 * ((x.A sw).length - s.regs.r10.toBitVec.toNat) + 1
    | .tail sw => fun s => 2 ^ 60 + 4 * ((x.A sw).length - s.regs.r10.toBitVec.toNat)
    | .strip => fun s => s.regs.rax.toBitVec.toNat

/-- Another state with the same words of the buffers' registers. -/
theorem Ord.keep {x : Args} {t s s' : MachineData} {sw : Bool} (h : Ord x t sw s) (a : s'.regs.rsp = s.regs.rsp) (b : Kraken.X64.SysV.SavedRegs s s') (c : s'.df = s.df)
    (d : Kept s s') (e : s'.regs.rdi = s.regs.rdi) (f : s'.regs.rdx = s.regs.rdx) (g : s'.regs.r8 = s.regs.r8) (i : s'.regs.rsi = s.regs.rsi) (j : s'.regs.rcx = s.regs.rcx) :
    Ord x t sw s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨a.trans h1, ⟨b.1.trans h2.1, b.2.1.trans h2.2.1, b.2.2.1.trans h2.2.2.1, b.2.2.2.1.trans h2.2.2.2.1, b.2.2.2.2.1.trans h2.2.2.2.2.1, b.2.2.2.2.2.trans h2.2.2.2.2.2⟩,
    c.trans h3, ⟨d.1.trans h4.1, d.2.1.trans h4.2.1, d.2.2.1.trans h4.2.2.1, d.2.2.2.trans h4.2.2.2⟩, by rw [e]; exact h5, by rw [f]; exact h6, by rw [g]; exact h7, by rw [i]; exact h8,
    by rw [j]; exact h9, h10, h11, h12, by rw [e]; exact h13, by rw [f]; exact h14, by rw [g]; exact h15, by rw [a]; exact h16⟩

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- `nat_xor__four`: four words of both. -/
theorem r_four {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) (.four sw) := by
  xenter hk
  obtain ⟨hO, hAo, h11, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hA53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := inc4 (by omega)
  have hiA : s.regs.r10.toBitVec.toNat + 4 ≤ (x.A sw).length := by omega
  obtain ⟨v0, v1, v2, v3, hold⟩ := old_four x sw (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) h10, hold]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hi4, h11] at hlt
    xcut (.four sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, h11, by rw [hi4]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) h10, out_four x sw (by omega)]
      xsep hm
    · rw [hi4]; omega
  ·
    rename_i hge
    xcut (.one sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, by rw [hi4]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) hiA, wordsRO_four _ s.regs.r10.toBitVec (x.B sw) h10, out_four x sw (by omega)]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_xor__one`: one word of both, or on to the longer one's rest. -/
theorem r_one {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) (.one sw) := by
  xenter hk
  obtain ⟨hO, hAo, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hA53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have h4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := inc4 (by omega)
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hcx] at hlt
    have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc1 (by omega)
    obtain ⟨v0, hold⟩ := old_one x sw (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
    simp only [Mem]
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) (by omega), ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hlt, hold]
    xrun hk
    xcut (.one sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, by rw [hi1]; omega⟩
    · simp only [Mem]
      simp only [word_eq] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) (by omega), ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.B sw) hlt,
        out_one x sw (by omega)]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge _
    have hge := ult_ge hge
    rw [hcx] at hge
    xcut (.tail sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, hge, Nat.le_trans h10 hBA⟩
    · exact hm
    · omega
  ·
    rename_i hge h4'
    have hge := ult_ge hge
    have h4' := ult_ge h4'
    rw [hcx] at hge
    rw [h4, hsi] at h4'
    xcut (.tail4 sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, by rw [sub3 (by omega), hsi], hge, h4'⟩
    · exact hm
    · omega

set_option maxHeartbeats 4000000 in
/-- `nat_xor__tail_four`: four words of the longer one. -/
theorem r_tail4 {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) (.tail4 sw) := by
  xenter hk
  obtain ⟨hO, hAo, h11, hB10, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hA53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have hi4 : (s.regs.r10.toBitVec + 4#64).toNat = s.regs.r10.toBitVec.toNat + 4 := inc4 (by omega)
  obtain ⟨v0, v1, v2, v3, hold⟩ := old_four x sw (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
  have w0 := opW_tail zero_right (A := x.A sw) hB10
  have w1 := opW_tail zero_right (A := x.A sw) (show (x.B sw).length ≤ s.regs.r10.toBitVec.toNat + 1 by omega)
  have w2 := opW_tail zero_right (A := x.A sw) (show (x.B sw).length ≤ s.regs.r10.toBitVec.toNat + 2 by omega)
  have w3 := opW_tail zero_right (A := x.A sw) (show (x.B sw).length ≤ s.regs.r10.toBitVec.toNat + 3 by omega)
  simp only [Mem]
  rw [wordsRO_four _ s.regs.r10.toBitVec (x.A sw) h10, hold]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hi4, h11] at hlt
    xcut (.tail4 sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, h11, by rw [hi4]; omega, by rw [hi4]; omega⟩
    · simp only [Mem]
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) h10, out_four x sw (by omega), w0, w1, w2, w3]
      xsep hm
    · rw [hi4]; omega
  ·
    xcut (.tail sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, by rw [hi4]; omega, by rw [hi4]; omega⟩
    · simp only [Mem]
      rw [hi4, wordsRO_four _ s.regs.r10.toBitVec (x.A sw) h10, out_four x sw (by omega), w0, w1, w2, w3]
      xsep hm
    · rw [hi4]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_xor__tail`: one word of the longer one, or the end. -/
theorem r_tail {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) (.tail sw) := by
  xenter hk
  obtain ⟨hO, hAo, hB10, h10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hA53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have hmax := max_sw x sw hBA
  simp only [Mem]
  xrun hk
  ·
    rename_i hlt
    have hlt := ult_lt hlt
    rw [hsi] at hlt
    have hi1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := inc1 (by omega)
    obtain ⟨v0, hold⟩ := old_one x sw (r := s.regs.r8.toBitVec) (j := s.regs.r10.toBitVec) (by omega)
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hlt, hold]
    xrun hk
    xcut (.tail sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hAo, by rw [hi1]; omega, by rw [hi1]; omega⟩
    · simp only [Mem]
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r10.toBitVec (x.A sw) hlt, out_one x sw (by omega), opW_tail zero_right hB10]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge := ult_ge hge
    rw [hsi] at hge
    have hn : s.regs.r10.toBitVec.toNat = (x.A sw).length := by omega
    have hN : x.n = (x.A sw).length := hmax
    xcut .strip
    · exact ⟨hsp, hsaved, hdf, hkept, hr8, by omega, ho, by show s.regs.rsi.toBitVec.toNat ≤ x.n; rw [hsi]; omega, hwO, hrS,
        fun j h1 h2 => absurd h2 (by have h1 : s.regs.rsi.toBitVec.toNat ≤ j := h1; rw [hsi] at h1; omega)⟩
    · unfold Out at hm
      rw [hdi, hdx, arrays_sw, hn, xorLoop_sw] at hm
      unfold Args.W
      rw [hN]
      simpa only [BitVec.sub_zero] using hm
    · show s.regs.rsi.toBitVec.toNat < _; rw [hsi]; omega

set_option maxHeartbeats 4000000 in
/-- `nat_xor__ordered`: is there room, and how many words has the shorter one? -/
theorem r_ord {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (sw : Bool) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) (.ord sw) := by
  xenter hk
  obtain ⟨hO, h9⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, hsi, hcx, hBA, hA53, ho, hrA, hrB, hwO, hrS⟩ := id hO
  have hmax := max_sw x sw hBA
  have h0 : Out x sw 0 = x.o := rfl
  simp only [Mem]
  xrun hk
  ·
    rename_i hfit _ h3
    have hfit := ult_ge hfit
    rw [h9, hsi] at hfit
    xcut (.one sw)
    · exact ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hfit, Nat.zero_le _⟩
    · simp only [Mem]
      rw [h0]
      exact hm
    · show 2 ^ 60 + 4 * ((x.A sw).length - 0) + 2 < 2 ^ 63; omega
  ·
    rename_i hfit _ h3
    have hfit := ult_ge hfit
    have h3 := ult_lt h3
    rw [h9, hsi] at hfit
    rw [show (3#64).toNat = 3 from rfl, hcx] at h3
    xcut (.four sw)
    · refine ⟨hO.keep rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hfit, by rw [sub3 (by omega), hcx], ?_⟩
      show 0 + 4 ≤ _; omega
    · simp only [Mem]
      rw [h0]
      exact hm
    · show 2 ^ 60 + 4 * ((x.A sw).length - 0) + 3 < 2 ^ 63; omega
  ·
    rename_i hfit
    have hfit := ult_lt hfit
    rw [h9, hsi] at hfit
    xend
    rw [hdi, hdx, hr8, hsp, arrays_sw] at hm
    exact xor_ret x.o (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (result_nofit x (by omega)) hm

set_option maxHeartbeats 4000000 in
/-- The entry: the longer input first. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hr8, hr9, ha53, hb53, ho53⟩, ⟨hra, hrb, hwo⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  have ea : (BitVec.ofNat 64 x.a.length).toNat = x.a.length := ofNat_lt (by omega)
  have eb : (BitVec.ofNat 64 x.b.length).toNat = x.b.length := ofNat_lt (by omega)
  have eo : s.regs.r9.toBitVec.toNat = x.o.length := by rw [hr9]; exact ofNat_lt (by omega)
  simp only [natXorC] at hmem
  xrun hk
  ·
    rename_i h
    have h := ult_ge h
    rw [hsi, hcx, ea, eb] at h
    xcut (.ord false)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hr8, by rw [hsi]; exact ea, by rw [hcx]; exact eb, h, ha53, ho53, hrA, hrB, hwO, hrS⟩, eo⟩
    · simp only [Mem]
      simp only [natXorC] at hm
      rw [hdi, hdx, hr8]
      show _ ⊨ _ ∗ _ ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.po ↦₆₄* x.o)) ∗ R)
      xsep hm
  ·
    rename_i h
    have h := ult_lt h
    rw [hsi, hcx, ea, eb] at h
    xcut (.ord true)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdx, hdi, hr8, by rw [show _ = _ from hcx]; exact eb, by rw [show _ = _ from hsi]; exact ea, Nat.le_of_lt h, hb53, ho53, hrB, hrA, hwO, hrS⟩, eo⟩
    · simp only [Mem]
      simp only [natXorC] at hm
      rw [hdi, hdx, hr8]
      show _ ⊨ _ ∗ _ ∗ (((x.pb ↦₆₄ᵣ* x.b) ∗ (x.pa ↦₆₄ᵣ* x.a) ∗ (x.po ↦₆₄* x.o)) ∗ R)
      xsep hm

set_option maxHeartbeats 4000000 in
/-- `nat_xor__strip`: a zero word at the top is taken off. -/
theorem r_strip {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natXorC.Outcome 0 x R ra t) .strip := by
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
      refine xor_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      exact result_strip x _ hrn hno hz (Or.inr hnz')
  ·
    rename_i hz0
    have h0 : s.regs.rax.toBitVec.toNat = 0 := by rw [hz0]; rfl
    xend
    rw [hr8, hsp] at hm
    refine xor_ret _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    exact result_strip x _ hrn hno hz (Or.inl h0)

/-- **`nat_xor` meets its contract**, its code placed anywhere. -/
theorem nat_xor_meets_code {k : Nat} (hk : XInfixAt code k) : natXorC.Meets 0 (Kraken.Labels.label! "nat_xor") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .ord sw => r_ord hk x R ra t sw
      | .four sw => r_four hk x R ra t sw
      | .one sw => r_one hk x R ra t sw
      | .tail4 sw => r_tail4 hk x R ra t sw
      | .tail sw => r_tail hk x R ra t sw
      | .strip => r_strip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Nat.XorRun
