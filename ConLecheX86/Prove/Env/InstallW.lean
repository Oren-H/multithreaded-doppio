import ConLecheX86.Prove.Env.InstallCv

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl)
open ConLecheX86.Prove.Env.InstallCv (envCvC top lim cnt size nameSet cells cellsPre cellsPost hdr crec exit_tail
  envCvC_pre zext32_toNat cells_even)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.Prove.Env.InstallW

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def codeAx : Program := ⸨prog|
env_install_axiom:
  movl $1, %edx
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  movl 16(%rdi), %ecx
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

def codeThm : Program := ⸨prog|
env_install_thm:
  movl $3, %edx
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  movl 16(%rdi), %ecx
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

def codeOp : Program := ⸨prog|
env_install_opaque:
  movl $1, %edx
  xorl %r8d, %r8d
  xorl %r9d, %r9d
  movl 16(%rdi), %ecx
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

def codeDefn : Program := ⸨prog|
env_install_defn:
  movzbl 1(%rdi), %edx
  movq 24(%rdi), %r9
  xorl %eax, %eax
  cmpl $2, %edx
  cmovneq %rax, %r9
  shll $8, %edx
  orl $2, %edx
  movl 16(%rdi), %ecx
  movl 20(%rdi), %r8d
  movq 1112(%r14), %rax
  movl 12(%rdi), %esi
  leaq (%rax,%rsi,8), %rsi
  movl 8(%rdi), %edi
  jmp env_install_cv⸩

/-! ## The ghost values and the contract -/

structure Kind where
  c0 : List (BitVec 64) → Nat
  val : List (BitVec 64) → Nat
  c3 : List (BitVec 64) → BitVec 64

/-- axiom and opaque (as an axiom). -/
def kAx : Kind := ⟨fun _ => 1, fun _ => 0, fun _ => 0#64⟩
/-- thm (its value is not kept). -/
def kThm : Kind := ⟨fun _ => 3, fun _ => 0, fun _ => 0#64⟩
/-- The hint byte of a definition record: byte 1 of `w0`. -/
def hintB (rw : List (BitVec 64)) : Nat := (rw.getD 0 0#64).toNat / 256 % 256
/-- defn: `2 + 256 * hint`, the value, the height when the hint is regular (2). -/
def kDefn : Kind :=
  ⟨fun rw => 2 + 256 * hintB rw, fun rw => (rw.getD 2 0#64).toNat / 2 ^ 32,
    fun rw => if hintB rw = 2 then rw.getD 3 0#64 else 0#64⟩

variable [XHost]

open X86WP.Heap.SepProp

inductive Cut | entry

/-- The registers at the entry cut. -/
def Base (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    Kraken.X64.Stack.EntryAligned s ∧ StackOK 0 s ∧ s.regs.rdi = t.regs.rdi

/-! ## Register values -/

omit [XHost] in
theorem hi32_mul8 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 = BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  have h1 : w.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! The definition wrapper's registers: the hint byte, c0's low half, the value, the height. -/

omit [XHost] in
theorem byte1_toNat (w : BitVec 64) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8))).toNat = w.toNat / 256 % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem defn_rdx (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) <<< 8 ||| 2#32)).toNat % 2 ^ 32 =
      2 + 256 * (w.toNat / 256 % 256) := by
  have hb := byte1_toNat w
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]
  have h1 : w.toNat / 256 % 256 * 2 ^ 8 % 2 ^ 32 = w.toNat / 256 % 256 * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  rw [h1, show (2#32).toNat = 2 from rfl, mul_two_pow_lor _ (show 2 < 2 ^ 8 by decide)]
  omega

omit [XHost] in
theorem defn_r8 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat % 2 ^ 32 = w.toNat / 2 ^ 32 := by
  have := w.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem defn_r9 (w v : BitVec 64) :
    (if (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) == 2#32) = false then 0#64 else v) =
      (if w.toNat / 256 % 256 = 2 then v else 0#64) := by
  have hb := byte1_toNat w
  by_cases h : w.toNat / 256 % 256 = 2
  · have : (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) == 2#32) = true := by
      rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hb, h]; rfl
    rw [if_pos h, this]; rfl
  · have : (BitVec.setWidth 32 (BitVec.setWidth 8 (w >>> 8)) == 2#32) = false := by
      rw [beq_eq_false_iff_ne]; intro e; apply h; rw [← hb, e]; rfl
    rw [if_neg h, this]; rfl

/-! ## The tail jump into `env_install_cv` -/

/-! ## The regions -/

/-! ## The contracts are met -/

/-! ## The pinned texts -/

end ConLecheX86.Prove.Env.InstallW
