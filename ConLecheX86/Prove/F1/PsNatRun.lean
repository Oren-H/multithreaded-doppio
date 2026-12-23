import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.Swar
import ConLecheX86.Prove.F1.PsNatVal
import ConLecheX86.Isa.Bits

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.PsNat

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Swar

variable [XHost]

inductive Cut | entry | lead0 | nodig | eight | test

/-- What every cut keeps: the frame, the cursor, the line invariant, the access facts and the six registers the
contract keeps. -/
def Frame (x : LineArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧
    X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
    s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- At `ps_nat__long`: the first 8 bytes are digits, `rax` is their word xor `0x30..30`. -/
def LongRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, s.regs.rax.toBitVec = xw x.L ∧
    ∀ i (hi : i < 8), IsD (x.L[i]'(by omega))

/-- At `ps_nat__nodigit`: the byte at `p` is not a digit. -/
def NoDigitRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, s.regs.rax.toBitVec = xw x.L ∧ ¬ IsD (x.L[0]'(by omega))

/-- At `ps_nat__zero`: the byte at `p` is `0`, the first non-digit is at `n`, `1 ≤ n < 8`, and `ecx = 8n + 7`. -/
def ZeroRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧ ∃ h8 : 8 ≤ x.L.length, x.L[0]'(by omega) = 0x30#8 ∧
    ∃ n, ∃ hn : n < 8, 1 ≤ n ∧ (∀ i (hi : i < n), IsD (x.L[i]'(by omega))) ∧ ¬ IsD (x.L[n]'(by omega)) ∧
      (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 8 * n + 7

/-- At `ps_nat__test`: `rdx = p + j` with `j ≥ 8`, the first `j` bytes digits, the first not `0`, `rax` their
value (modulo `2^64`). -/
def TestRegs (x : LineArgs) (t s : MachineData) : Prop :=
  Frame x t s ∧
    ∃ j, ∃ _ : j < x.L.length, 8 ≤ j ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 j ∧
      (∀ i (hi : i < j), IsD (x.L[i]'(by omega))) ∧ x.L[0]'(by omega) ≠ 0x30#8 ∧
      s.regs.rax.toBitVec = BitVec.ofNat 64 (val x.L j)

/-- The loop's measure: the bytes of `L` from `rdx` on. -/
def dist (x : LineArgs) (s : MachineData) : Nat :=
  x.L.length - (s.regs.rdx.toBitVec - x.p).toNat

/-- A jump to a give-up: the contract's end, the caller's frame unchanged. -/
theorem pn_end {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {A : SepProp} {a : Int64}
    (ha : GiveUp a) (hm : st.dmem ⊨ A ∗ (x.p ↦ᵣ x.L) ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) :
    psNatC.Outcome 0 x R ra t ⟨st, a⟩ := by
  refine Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `ps_nat`: what the contract's outcome asks, from the result and the memory. -/
theorem pn_ret {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : psNatC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.p ↦ᵣ x.L) ∗ R)) :
    psNatC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [psNatC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The regions -/

omit [XHost] in
theorem entry_n {L : List (BitVec 8)} (h8 : 8 ≤ L.length) (hm0 : (mk L == 0#64) = false) :
    ∃ n, ∃ hn : n < 8, (∀ i (hi : i < n), IsD (L[i]'(by omega))) ∧ ¬ IsD (L[n]'(by omega)) ∧
      (mk L).ctz.toNat = 8 * n + 7 := by
  have hnall : ¬ ∀ i (hi : i < 8), IsD (L[i]'(by omega)) := by
    intro h
    rw [(mk_eq_zero_iff h8).2 h] at hm0
    exact absurd hm0 (by decide)
  obtain ⟨n, hn, hd, hnd⟩ := first_nd h8 hnall
  exact ⟨n, hn, hd, hnd, ctz_mk h8 hn hd hnd⟩

omit [XHost] in
theorem ctz32 {c : BitVec 64} {n : Nat} (hc : c.toNat = 8 * n + 7) (hn : n < 8) :
    (BitVec.setWidth 32 c).toNat = 8 * n + 7 := by
  rw [BitVec.toNat_setWidth, hc]
  exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 32 = 4294967296 := rfl; omega)

omit [XHost] in
theorem ctz7 {c : BitVec 64} {n : Nat} (hc : c.toNat = 8 * n + 7) (hn : n < 8) :
    BitVec.setWidth 32 c = 7#32 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, ctz32 hc hn, show (7#32).toNat = 7 from rfl]
  constructor <;> intro h <;> omega

end ConLecheX86.Prove.F1.PsNat
