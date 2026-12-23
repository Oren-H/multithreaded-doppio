import ConLecheX86Text.F2
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F5.HLB

/-! ## `has_loose_bvar` -/

def h0 : Program := ⸨prog|
has_loose_bvar:
    movq %rsi, %rdx
    movl $1, %esi
    jmp has_loose_bvar_in⸩

/-! ## `has_loose_bvar_in` -/

def i0 : Program := ⸨prog|
has_loose_bvar_in:
    xorl %eax, %eax
    testq %rsi, %rsi
    je has_loose_bvar_in__ret
    movq %rdi, %rcx
    orq %rsi, %rcx
    shrq $32, %rcx
    jne cl_exhausted
    cmpb $240, 1(%r15,%rdx,4)
    jae has_loose_bvar_in_go_m
    jmp has_loose_bvar_in_go⸩

def i1 : Program := ⸨prog|
has_loose_bvar_in__ret:
    retq⸩

/-! ## `has_loose_bvar_in_go` -/

def g0 : Program := ⸨prog|
has_loose_bvar_in_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbp
    movq %rsi, %r12
    movl %edx, %ebx⸩

def g1 : Program := ⸨prog|
has_loose_bvar_in_go__loop:
    movzwl 2(%r15,%rbx,4), %eax
    cmpl $65535, %eax
    je has_loose_bvar_in_go__walk
    cmpq %rbp, %rax
    jbe has_loose_bvar_in_go__false⸩

def g2 : Program := ⸨prog|
has_loose_bvar_in_go__walk:
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $5, %eax
    je has_loose_bvar_in_go__app
    cmpl $6, %eax
    je has_loose_bvar_in_go__bin
    cmpl $7, %eax
    je has_loose_bvar_in_go__bin
    cmpl $1, %eax
    je has_loose_bvar_in_go__bvar
    cmpl $8, %eax
    je has_loose_bvar_in_go__let
    cmpl $11, %eax
    je has_loose_bvar_in_go__proj⸩

def g3 : Program := ⸨prog|
has_loose_bvar_in_go__false:
    xorl %eax, %eax⸩

def g4 : Program := ⸨prog|
has_loose_bvar_in_go__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def g5 : Program := ⸨prog|
has_loose_bvar_in_go__bvar:
    movq 8(%r15,%rbx,4), %rcx
    xorl %eax, %eax
    subq %rbp, %rcx
    jb has_loose_bvar_in_go__out
    cmpq %r12, %rcx
    setb %al
    jmp has_loose_bvar_in_go__out⸩

def g6 : Program := ⸨prog|
has_loose_bvar_in_go__app:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 8(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go
    testl %eax, %eax
    jne has_loose_bvar_in_go__out
    movl 4(%r15,%rbx,4), %ebx
    jmp has_loose_bvar_in_go__loop⸩

def g7 : Program := ⸨prog|
has_loose_bvar_in_go__bin:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 4(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go
    testl %eax, %eax
    jne has_loose_bvar_in_go__out
    addq $1, %rbp
    movl 8(%r15,%rbx,4), %ebx
    jmp has_loose_bvar_in_go__loop⸩

def g8 : Program := ⸨prog|
has_loose_bvar_in_go__let:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 8(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go
    testl %eax, %eax
    jne has_loose_bvar_in_go__out
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 12(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go
    testl %eax, %eax
    jne has_loose_bvar_in_go__out
    addq $1, %rbp
    movl 24(%r15,%rbx,4), %ebx
    jmp has_loose_bvar_in_go__loop⸩

def g9 : Program := ⸨prog|
has_loose_bvar_in_go__proj:
    movl 12(%r15,%rbx,4), %ebx
    jmp has_loose_bvar_in_go__loop⸩

/-- `has_loose_bvar` (3 instructions). -/
def codeH : Program := h0
def codeI : Program := i0 ++ i1
/-- `has_loose_bvar_in_go` (63 instructions). -/
def codeG : Program := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9

/-- `has_loose_bvar_in_go_m` block 0 (the entry, 7 instructions). -/
def m0 : Program := ⸨prog|
has_loose_bvar_in_go_m:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzwl 2(%r15,%rdx,4), %eax
    cmpl $65535, %eax
    je has_loose_bvar_in_go_m__tag
    cmpq %rdi, %rax
    jbe has_loose_bvar_in_go_m__false⸩

/-- `has_loose_bvar_in_go_m` block 1 (`tag`, 13 instructions). -/
def m1 : Program := ⸨prog|
has_loose_bvar_in_go_m__tag:
    movzbl 0(%r15,%rdx,4), %eax
    cmpl $1, %eax
    je has_loose_bvar_in_go_m__bvar
    cmpl $5, %eax
    je has_loose_bvar_in_go_m__memo
    cmpl $6, %eax
    je has_loose_bvar_in_go_m__memo
    cmpl $7, %eax
    je has_loose_bvar_in_go_m__memo
    cmpl $8, %eax
    je has_loose_bvar_in_go_m__memo
    cmpl $11, %eax
    je has_loose_bvar_in_go_m__memo⸩

/-- `has_loose_bvar_in_go_m` block 2 (`false`, 2 instructions). -/
def m2 : Program := ⸨prog|
has_loose_bvar_in_go_m__false:
    xorl %eax, %eax
    retq⸩

/-- `has_loose_bvar_in_go_m` block 3 (`bvar`, 6 instructions). -/
def m3 : Program := ⸨prog|
has_loose_bvar_in_go_m__bvar:
    movq 8(%r15,%rdx,4), %rcx
    xorl %eax, %eax
    subq %rdi, %rcx
    jb has_loose_bvar_in_go_m__ret
    cmpq %rsi, %rcx
    setb %al⸩

/-- `has_loose_bvar_in_go_m` block 4 (`ret`, 1 instructions). -/
def m4 : Program := ⸨prog|
has_loose_bvar_in_go_m__ret:
    retq⸩

/-- `has_loose_bvar_in_go_m` block 5 (`memo`, 18 instructions). -/
def m5 : Program := ⸨prog|
has_loose_bvar_in_go_m__memo:
    movq %rdi, %rcx
    shrq $32, %rcx
    jne has_loose_bvar_in_go
    movq %rdi, %rcx
    shlq $32, %rcx
    movl %edx, %r8d
    orq %r8, %rcx
    movabsq $11400714819323198485, %r9
    imulq %rcx, %r9
    shrq $38, %r9
    andq $-16, %r9
    addq 1488(%r14), %r9
    cmpq %rcx, 0(%r9)
    jne has_loose_bvar_in_go_m__miss
    cmpl %esi, 8(%r9)
    jne has_loose_bvar_in_go_m__miss
    movl 12(%r9), %eax
    retq⸩

/-- `has_loose_bvar_in_go_m` block 6 (`miss`, 26 instructions). -/
def m6 : Program := ⸨prog|
has_loose_bvar_in_go_m__miss:
    pushq %rcx
    pushq %r9
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbp
    movq %rsi, %r12
    movl %edx, %ebx
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $5, %eax
    je has_loose_bvar_in_go_m__app
    cmpl $8, %eax
    je has_loose_bvar_in_go_m__let
    cmpl $11, %eax
    je has_loose_bvar_in_go_m__proj
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 4(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    testl %eax, %eax
    jne has_loose_bvar_in_go_m__out
    leaq 1(%rbp), %rdi
    movq %r12, %rsi
    movl 8(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    jmp has_loose_bvar_in_go_m__out⸩

/-- `has_loose_bvar_in_go_m` block 7 (`app`, 11 instructions). -/
def m7 : Program := ⸨prog|
has_loose_bvar_in_go_m__app:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 8(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    testl %eax, %eax
    jne has_loose_bvar_in_go_m__out
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 4(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    jmp has_loose_bvar_in_go_m__out⸩

/-- `has_loose_bvar_in_go_m` block 8 (`let`, 17 instructions). -/
def m8 : Program := ⸨prog|
has_loose_bvar_in_go_m__let:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 8(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    testl %eax, %eax
    jne has_loose_bvar_in_go_m__out
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 12(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    testl %eax, %eax
    jne has_loose_bvar_in_go_m__out
    leaq 1(%rbp), %rdi
    movq %r12, %rsi
    movl 24(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m
    jmp has_loose_bvar_in_go_m__out⸩

/-- `has_loose_bvar_in_go_m` block 9 (`proj`, 4 instructions). -/
def m9 : Program := ⸨prog|
has_loose_bvar_in_go_m__proj:
    movq %rbp, %rdi
    movq %r12, %rsi
    movl 12(%r15,%rbx,4), %edx
    callq has_loose_bvar_in_go_m⸩

/-- `has_loose_bvar_in_go_m` block 10 (`out`, 10 instructions). -/
def m10 : Program := ⸨prog|
has_loose_bvar_in_go_m__out:
    movq 24(%rsp), %r9
    movq 32(%rsp), %rcx
    movq %rcx, 0(%r9)
    movl %r12d, 8(%r9)
    movl %eax, 12(%r9)
    popq %r12
    popq %rbp
    popq %rbx
    addq $16, %rsp
    retq⸩

/-- `has_loose_bvar_in_go_m`. -/
def codeM : Program := m0 ++ m1 ++ m2 ++ m3 ++ m4 ++ m5 ++ m6 ++ m7 ++ m8 ++ m9 ++ m10

/-- The whole file. -/
def code : Program := codeH ++ codeI ++ codeG ++ codeM

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.has_loose_bvar := by rfl

end ConLecheX86.F2.Prove.F5.HLB
