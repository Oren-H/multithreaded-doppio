import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-! ## The text, one block per label -/

def cg0 : Program := ⸨prog|
ib_ctor_groups:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq %rsi, 0(%rsp)
    movq 40(%rbx), %rax
    movq (%rax), %rax
    shrq $16, %rax
    movzwl %ax, %eax
    movq %rax, 16(%rsp)
    leaq (,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 8(%rsp)
    movl 0(%rbx), %eax
    imulq $4, %rax, %rax
    movq 40(%rbx), %r12
    leaq 8(%r12,%rax,8), %r12
    xorl %r13d, %r13d⸩

def cg1 : Program := ⸨prog|
ib_ctor_groups__p1:
    cmpq 16(%rsp), %r13
    jae ib_ctor_groups__p2
    xorl %eax, %eax
    cmpl $1, 0(%rbx)
    je ib_ctor_groups__store
    movl 12(%rbx), %edi
    movl 28(%r12), %eax
    addq %rax, %rdi
    movl 16(%r12), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je ib_ctor_groups__none⸩

def cg2 : Program := ⸨prog|
ib_ctor_groups__head:
    cmpb $5, 0(%r15,%rax,4)
    jne ib_ctor_groups__headed
    movl 4(%r15,%rax,4), %eax
    jmp ib_ctor_groups__head⸩

def cg3 : Program := ⸨prog|
ib_ctor_groups__headed:
    cmpb $4, 0(%r15,%rax,4)
    jne ib_ctor_groups__none
    movl 12(%r15,%rax,4), %ecx
    cmpl 28(%rbx), %ecx
    jne ib_ctor_groups__none
    movl 8(%r15,%rax,4), %edx
    movq 0(%rsp), %rsi
    xorl %ecx, %ecx⸩

def cg4 : Program := ⸨prog|
ib_ctor_groups__find:
    cmpl 0(%rbx), %ecx
    jae ib_ctor_groups__none
    cmpl (%rsi,%rcx,4), %edx
    je ib_ctor_groups__hit
    addq $1, %rcx
    jmp ib_ctor_groups__find⸩

def cg5 : Program := ⸨prog|
ib_ctor_groups__hit:
    movl %ecx, %eax
    jmp ib_ctor_groups__store⸩

def cg6 : Program := ⸨prog|
ib_ctor_groups__none:
    movl 0(%rbx), %eax⸩

def cg7 : Program := ⸨prog|
ib_ctor_groups__store:
    movq 8(%rsp), %rcx
    movl %eax, (%rcx,%r13,4)
    addq $32, %r12
    addq $1, %r13
    jmp ib_ctor_groups__p1⸩

def cg8 : Program := ⸨prog|
ib_ctor_groups__p2:
    movq 56(%rbx), %r12
    xorl %r13d, %r13d
    xorl %ebp, %ebp
    movq 48(%rbx), %r11⸩

def cg9 : Program := ⸨prog|
ib_ctor_groups__m:
    cmpl 0(%rbx), %ebp
    jae ib_ctor_groups__done
    movl %r13d, 16(%r11)
    movl 0(%rbx), %eax
    imulq $4, %rax, %rax
    movq 40(%rbx), %r10
    leaq 8(%r10,%rax,8), %r10
    xorl %r9d, %r9d
    movq 8(%rsp), %r8⸩

def cg10 : Program := ⸨prog|
ib_ctor_groups__j:
    cmpq 16(%rsp), %r9
    jae ib_ctor_groups__mend
    cmpl (%r8,%r9,4), %ebp
    jne ib_ctor_groups__jnext
    movl 8(%r10), %eax
    movl %eax, 0(%r12)
    movl 16(%r10), %eax
    movl %eax, 4(%r12)
    movl 28(%r10), %eax
    movl %eax, 8(%r12)
    movl %ebp, 12(%r12)
    movl 12(%r10), %eax
    movq 1112(%r14), %rcx
    leaq (%rcx,%rax,8), %rcx
    movq %rcx, 16(%r12)
    addq $24, %r12
    addq $1, %r13⸩

def cg11 : Program := ⸨prog|
ib_ctor_groups__jnext:
    addq $32, %r10
    addq $1, %r9
    jmp ib_ctor_groups__j⸩

def cg12 : Program := ⸨prog|
ib_ctor_groups__mend:
    movl %r13d, %eax
    subl 16(%r11), %eax
    movl %eax, 20(%r11)
    addq $40, %r11
    addl $1, %ebp
    jmp ib_ctor_groups__m⸩

def cg13 : Program := ⸨prog|
ib_ctor_groups__done:
    movl %r13d, 4(%rbx)
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program :=
  cg0 ++ cg1 ++ cg2 ++ cg3 ++ cg4 ++ cg5 ++ cg6 ++ cg7 ++ cg8 ++ cg9 ++ cg10 ++ cg11 ++ cg12 ++ cg13

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_ctor_groups := by rfl

end ConLecheX86.F2.Prove.F11.Blk
