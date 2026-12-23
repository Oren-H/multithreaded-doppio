import ConLecheX86.F2.Prove.F9.Sg.GatesLib
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg.StrEnv

def b0 : Program := ⸨prog|
sg_str_env:
  subq $8, %rsp
  callq byte_arr_ok
  testl %eax, %eax
  je sg_str_env__no
  movl 8588(%r14), %edi
  xorl %esi, %esi
  movl 14984(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je sg_str_env__no
  movl 8304(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8328(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8332(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8324(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8192(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8360(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 8364(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movl 15004(%r14), %edi
  xorl %esi, %esi
  movl 21388(%r14), %edx
  movl $1, %ecx
  callq nat_shape
  testl %eax, %eax
  je sg_str_env__no
  movl 21384(%r14), %edi
  callq env_find
  testq %rax, %rax
  je sg_str_env__no
  movzbl 0(%rax), %ecx
  cmpl $2, %ecx
  jne sg_str_env__no
  movl 12(%rax), %ecx
  cmpl $0, (%rdx,%rcx,8)
  jne sg_str_env__no
  movl 20(%rax), %eax
  jmp sg_str_env__out⸩

def b1 : Program := ⸨prog|
sg_str_env__no:
  xorl %eax, %eax⸩

def b2 : Program := ⸨prog|
sg_str_env__out:
  addq $8, %rsp
  retq⸩

/-- `sg_str_env`. -/
def code : Program := b0 ++ b1 ++ b2

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

inductive Cut (G : Type) | entry | out (v : Option Handle) (g : G)

variable [XHost] {A : ArmsIR}

/-- The cells of the frame: the return cell and the 8 free bytes. -/
def Fr (ra : Int64) (r : BitVec 64) : SepProp := (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - 8#64) 8

def cuts (x : AArgsR A Unit) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut A.G) where
  lab
    | .entry => "sg_str_env"
    | .out .. => "sg_str_env__out"
  pre
    | .entry => fun s => s = t ∧ s.df = false
    | .out v g => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.df = false ∧
        (s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
          s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15) ∧
        A.Grows x.σ x.g x.σ g ∧ coreM A (strEnvM A (fvxR A x)) x.σ = .ok (v, x.σ) ∧ resOH A v x.σ s
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((strEnvA A).pre x t.noMem ∗ R))
    | .out _ g => fun _ => Satisfies (ACellsR A x.S x.B x.d x.σ g ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ (Fr ra t.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 1
    | .out .. => fun _ => 0

end

end ConLecheX86.F2.Prove.F9.Sg.StrEnv
