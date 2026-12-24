import ConLecheX86.Hand.Prove.F1.PsHexState
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

def b0 : Program := ⸨prog|
ps_hex:
  pushq %rsi
  callq ps_str
  popq %rsi
  testl $1, %eax
  jne cl_reject
  shrq %rax
  cmpq 2176(%r14), %rax
  ja cl_exhausted
  movq (%rsi), %rdi
  movq 1616(%r14), %r8
  movq %r8, (%rsi)
  movq %rax, 8(%rsi)
  xorl %r9d, %r9d⸩

def b1 : Program := ⸨prog|
ps_hex__pair:
  cmpq %rax, %r9
  je ps_hex__done
  movzbl (%rdi,%r9,2), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_hex__lo
  subl $49, %ecx
  cmpl $5, %ecx
  ja cl_reject
  addl $10, %ecx⸩

def b2 : Program := ⸨prog|
ps_hex__lo:
  movzbl 1(%rdi,%r9,2), %r10d
  subl $48, %r10d
  cmpl $9, %r10d
  jbe ps_hex__byte
  subl $49, %r10d
  cmpl $5, %r10d
  ja cl_reject
  addl $10, %r10d⸩

def b3 : Program := ⸨prog|
ps_hex__byte:
  shll $4, %ecx
  addl %r10d, %ecx
  movb %cl, (%r8,%r9)
  addq $1, %r9
  jmp ps_hex__pair⸩

def b4 : Program := ⸨prog|
ps_hex__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The contract -/

variable [XHost]

/-- The contract: `ps_str`'s precondition; the value's bytes in STRBUF, its base and size in the slot. -/
def psHexC : Contract StrArgs where
  pre := psStrC.pre
  args := psStrC.args
  acc := psStrC.acc
  post x _ s := ∃∗ buf' : List (BitVec 8),
    ⌜HexRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec buf'⌝ ∗
    ((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄* [x.base, s.regs.rax.toBitVec]) ∗ (x.base ↦ₛ buf'))
  ends _ t a s := GiveUpAt t a s

omit [XHost] in
theorem slot_eq (a u v : BitVec 64) : (a ↦₆₄* [u, v]) = ((a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ v)) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

omit [XHost] in
/-- The grant of `dg + 16` bytes below the entry's `rsp`: the pad word, the call's return cell, the callee's grant. -/
theorem grant_pad (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

/-- The callee's stack at a call made 16 bytes below the entry. -/
theorem stackAt_call16 {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (_ : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- A call's post with two ghost values: opened under the WP judgement. -/
theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) := by
  intro m hm
  have hm' : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
    obtain ⟨h, hh, hk⟩ := hm
    simp only [sepExists_sepConj, sepConj_sepExists] at hh
    obtain ⟨a, b, hh⟩ := hh
    simp only [] at hh
    rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
    exact ⟨a, b, hh.1, h, hh.2, hk⟩
  obtain ⟨a, b, hφ, hm'⟩ := hm'
  exact h a b hφ m hm'

inductive Cut
  | entry
  /-- `ps_hex__pair`: `|h.v|` pairs decoded -/
  | pair (h : Hx)
  /-- `ps_hex__lo`: the high digit `a` of the next pair read -/
  | lo (h : Hx) (a : Nat)
  /-- `ps_hex__byte`: both digits read -/
  | byte (h : Hx) (a b : Nat)

/-- What holds at the cuts of the loop. -/
def Common (x : StrArgs) (h : Hx) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ X86WP.RdOK x.p x.L.length ∧ X86WP.WrOK x.base x.cap ∧
  s.regs.rax.toBitVec = BitVec.ofNat 64 h.m ∧ s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 h.n ∧
  s.regs.rdi.toBitVec = h.src ∧ s.regs.r8.toBitVec = x.base ∧
  s.regs.r9.toBitVec = BitVec.ofNat 64 h.v.length ∧ HInv x h

/-- The memory at the cuts of the loop. -/
def loopMem (dg : Nat) (x : StrArgs) (h : Hx) (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
    (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄ x.base) ∗ ((x.sl + 8#64) ↦₆₄ BitVec.ofNat 64 h.m) ∗
      (x.base ↦ₛ h.buf)) ∗ R)

def cuts (dg : Nat) (x : StrArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ps_hex" | .pair _ => "ps_hex__pair" | .lo _ _ => "ps_hex__lo" | .byte _ _ _ => "ps_hex__byte"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ psHexC.args x s ∧ psHexC.acc x s ∧ StackAt (dg + 16) s.regs.rsp.toBitVec
    | .pair h => fun s => Common x h t s
    | .lo h a => fun s => Common x h t s ∧ h.v.length < h.m ∧ a ≤ 15 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 a ∧
        ((sbytes h.str)[2 * h.v.length]?).bind Spec.hexDigit? = some a
    | .byte h a b => fun s => Common x h t s ∧ h.v.length < h.m ∧ a ≤ 15 ∧ b ≤ 15 ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 a ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 b ∧
        ((sbytes h.str)[2 * h.v.length]?).bind Spec.hexDigit? = some a ∧
        ((sbytes h.str)[2 * h.v.length + 1]?).bind Spec.hexDigit? = some b
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ (psHexC.pre x t.noMem ∗ R))
    | .pair h | .lo h _ | .byte h _ _ => fun s => Satisfies (loopMem dg x h R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64 * 3
    | .pair h => fun _ => (h.m - h.v.length) * 3 + 2
    | .lo h _ => fun _ => (h.m - h.v.length) * 3 + 1
    | .byte h _ _ => fun _ => (h.m - h.v.length) * 3

theorem rej : GiveUp (Kraken.Labels.label! "cl_reject") := Or.inr (Or.inl rfl)

theorem exh : GiveUp (Kraken.Labels.label! "cl_exhausted") := Or.inr (Or.inr rfl)

/-- A give-up: the contract's end, the caller's frame unchanged. -/
theorem h_end {dg : Nat} {x : StrArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A B : SepProp}
    (ha : GiveUp a) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ A ∗ B ∗ R) :
    psHexC.Outcome (dg + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩

/-- A give-up from the loop. -/
theorem l_end {dg : Nat} {x : StrArgs} {h : Hx} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    {r : BitVec 64} (ha : GiveUp a) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ loopMem dg x h R ra r) :
    psHexC.Outcome (dg + 16) x R ra t ⟨st, a⟩ := by
  unfold loopMem at hm
  rw [← sepConj_assoc (memRegion _ _)] at hm
  exact h_end ha hsaved hdf hkept hm

end ConLecheX86.Hand.Prove.F1.PsHex
