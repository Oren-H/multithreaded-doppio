import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Cap16.DrvFoldF
import ConLecheX86.Prove.F9.DeclTbl30C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.ClCheckCap

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at addr_boot addr_zero ArgCells saved0 exitCells_def exit_cells_open carve boot_of_ult wr_from callPre_def BootOK Wof Lof ArgCellsOf RO3 GrantAcc Cut wbase_aligned)

/-- The text of the capped set, its main block. -/
def b0 : Program := ⸨prog|
cl_check:
  movq %r8, %rax
  negq %rax
  andl $2097151, %eax
  leaq 2097152(%rax), %r11
  cmpq %r11, %r9
  jb cl_check__small
  leaq (%r8,%rax), %r10
  leaq 0(%r10), %r11
  movq %rsp, 0(%r11)
  movq %rbx, 8(%r11)
  movq %rbp, 16(%r11)
  movq %r12, 24(%r11)
  movq %r13, 32(%r11)
  movq %r14, 40(%r11)
  movq %r15, 48(%r11)
  movq %r11, %r14
  movq %r10, 512(%r14)
  movq %rdi, 1408(%r14)
  movq %rsi, 520(%r14)
  movq %rdx, 1416(%r14)
  movq %rcx, 1424(%r14)
  subq %rax, %r9
  movq %r9, 1208(%r14)
  movabsq $4611686018427387904, %rax
  movq %rax, 64(%r14)
  leaq 2097152(%r10), %rsp
  callq entry_layout
  movq 2144(%r14), %r15
  movq 1216(%r14), %rsp
  callq fr_main
  callq cap_tiers
  callq drv_fold
  movl $0, %eax
  movq 8(%r14), %rbx
  movq 16(%r14), %rbp
  movq 24(%r14), %r12
  movq 32(%r14), %r13
  movq 48(%r14), %r15
  movq 0(%r14), %rsp
  movq 40(%r14), %r14
  retq⸩

/-- The whole text: the main block and the NO_CLAIM block (unchanged). -/
def code : Program := b0 ++ ConLecheX86.Prove.F9.ClCheck.b1

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

def FrontOutT (I : ConLecheX86.Prove.F9.Decl.Iface) (tier : I.P.St → I.P.St) (Ok : I.P.St → Prop)
    (Lv : I.P.St → I.G → I.P.Rec → Prop) (Tl : I.P.St → I.G → Prop)
    (b pb : ByteArray) (S B lo : BitVec 64) (t : MachineData) : SepProp :=
  ∃∗ q : FrontGhost I,
    ⌜(∃ σ, I.P.front b pb = .ok (σ, q.rs) ∧ Ok σ ∧ q.σ0 = tier σ) ∧ ConLecheX86.Prove.F9.Decl.DeclShape q.d ∧
      q.os.length < 2 ^ 32 ∧ ConLecheX86.Prove.F9.Decl.RecsV I q.d q.os q.rs q.σ0 ∧ (∀ r ∈ q.rs, Lv q.σ0 q.g0 r) ∧
      I.LoOK q.g0 lo ∧ ConLecheX86.Prove.F9.Decl.AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length) ∧ Tl q.σ0 q.g0⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells I S B q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells S q.ob q.os) ∗
      StackCells lo t)

omit [XHost] in
/-- Two `anyHeap` parts are one. -/
theorem any2 {F : SepProp} : anyHeap ∗ (anyHeap ∗ F) ⊢ anyHeap ∗ F := by
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Prove.F9.ClCheckCap
