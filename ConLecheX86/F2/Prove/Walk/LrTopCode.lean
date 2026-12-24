import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.LrTopCode

/-- `inst_lr:` (40 instructions). -/
def t0 : Program := ⸨prog|
inst_lr:
  testl $512, (%r15,%rdi,4)
  je inst_lr__rev
  cmpw $0, 2(%r15,%rdi,4)
  je inst_lr__lv
  movl 8(%r15,%rcx,4), %eax
  movl 16(%r15,%rax,4), %eax
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  movl 12(%r9), %eax
  movl (%r8,%rax,8), %r10d
  leaq 4(%r8,%rax,8), %r9
  movl 12(%r15,%rcx,4), %eax
  leaq 16(%r15,%rax,4), %r11
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $136, %rsp
  movq %rdi, 32(%rsp)
  movq %rsi, 40(%rsp)
  movq %rdx, 48(%rsp)
  movq %rcx, 56(%rsp)
  cmpq $0, 536(%r14)
  jne inst_lr__two
  cmpq $65534, %rdx
  ja inst_lr__two
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq %rdx, %r8
  ja inst_lr__two
  testl %r10d, %r10d
  je inst_lr__two
  movq %r11, 8(%rsp)
  cmpq $11, %rdx
  ja inst_lr__nokeep
  movq $0, 80(%rsp)
  movq $0, 88(%rsp)
  movq $0, 96(%rsp)
  movq $0, 104(%rsp)
  movq $0, 112(%rsp)
  movq $0, 120(%rsp)
  movl %ecx, 80(%rsp)
  movq %rdx, %r8
  negq %r8⸩

/-- `inst_lr__cp:` (42 instructions). -/
def t1 : Program := ⸨prog|
inst_lr__cp:
  movl (%rsi,%r8,4), %eax
  movl %eax, 128(%rsp,%r8,4)
  addq $1, %r8
  jne inst_lr__cp
  leaq 8388608(%rdx), %r13
  shlq $32, %r13
  orq %rdi, %r13
  movq %r13, 72(%rsp)
  imulq $1821285621, %r13, %r12
  addq 120(%rsp), %r12
  imulq $1821285621, %r12, %r12
  addq 112(%rsp), %r12
  imulq $1821285621, %r12, %r12
  addq 104(%rsp), %r12
  addq 80(%rsp), %r12
  imulq $-1640531535, %r12, %r12
  shrq $32, %r12
  andq 3600(%r14), %r12
  addq 3608(%r14), %r12
  movq %r12, 64(%rsp)
  cmpq %r13, (%r12)
  jne inst_lr__miss
  movq 120(%rsp), %rax
  cmpq %rax, 8(%r12)
  jne inst_lr__miss
  movq 112(%rsp), %rax
  cmpq %rax, 16(%r12)
  jne inst_lr__miss
  movq 104(%rsp), %rax
  cmpq %rax, 24(%r12)
  jne inst_lr__miss
  movq 96(%rsp), %rax
  cmpq %rax, 40(%r12)
  jne inst_lr__miss
  movq 88(%rsp), %rax
  cmpq %rax, 48(%r12)
  jne inst_lr__miss
  movq 80(%rsp), %rax
  cmpq %rax, 56(%r12)
  jne inst_lr__miss
  movl 32(%r12), %eax
  jmp inst_lr__out⸩

/-- `inst_lr__nokeep:` (1 instructions). -/
def t2 : Program := ⸨prog|
inst_lr__nokeep:
  movq $0, 64(%rsp)⸩

/-- `inst_lr__miss:` (1 instructions). -/
def t3 : Program := ⸨prog|
inst_lr__miss:
  xorl %r8d, %r8d⸩

/-- `inst_lr__idl:` (14 instructions). -/
def t4 : Program := ⸨prog|
inst_lr__idl:
  movl (%r11,%r8,4), %ecx
  cmpb $20, (%r15,%rcx,4)
  jne inst_lr__names
  movl 8(%r15,%rcx,4), %ecx
  cmpl (%r9,%r8,4), %ecx
  jne inst_lr__names
  addq $1, %r8
  cmpq %r10, %r8
  jb inst_lr__idl
  addq $136, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `inst_lr__rev:` (2 instructions). -/
def t5 : Program := ⸨prog|
inst_lr__rev:
  xorl %ecx, %ecx
  jmp inst_rev_range_c⸩

/-- `inst_lr__lv:` (2 instructions). -/
def t6 : Program := ⸨prog|
inst_lr__lv:
  movq %rcx, %rsi
  jmp wm_lv⸩

/-- `inst_lr__names:` (11 instructions). -/
def t7a : Program := ⸨prog|
inst_lr__names:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movq 56(%rsp), %rax
  movl 8(%r15,%rax,4), %eax
  leal (%rax,%rax), %ecx
  andl $65520, %ecx
  movq 335478792(%r14,%rcx), %rbx
  cmpq %rax, 335478784(%r14,%rcx)
  jne inst_lr__npold
  cmpl %r10d, -4(%rbx)
  je inst_lr__pin⸩

/-- `inst_lr__npold:` (3 instructions). -/
def t7 : Program := ⸨prog|
inst_lr__npold:
  movl %r10d, %r8d
  movabsq $11400714819323198485, %rdx
  xorl %ecx, %ecx⸩

/-- `inst_lr__nh:` (17 instructions). -/
def t8 : Program := ⸨prog|
inst_lr__nh:
  movl (%r9,%rcx,4), %eax
  addq %rax, %r8
  imulq %rdx, %r8
  addq $1, %rcx
  cmpq %r10, %rcx
  jb inst_lr__nh
  shrq $46, %r8
  andq $262140, %r8
  movq 3632(%r14), %rbx
  addq $16777216, %rbx
  movl 8(%rbx,%r8), %eax
  testl %eax, %eax
  je inst_lr__nopool
  cmpl %r10d, (%rbx,%rax)
  jne inst_lr__nopool
  leaq 4(%rbx,%rax), %rbx
  xorl %ecx, %ecx⸩

/-- `inst_lr__npc:` (12 instructions). -/
def t9 : Program := ⸨prog|
inst_lr__npc:
  movl (%rbx,%rcx,4), %eax
  cmpl (%r9,%rcx,4), %eax
  jne inst_lr__nopool
  addq $1, %rcx
  cmpq %r10, %rcx
  jb inst_lr__npc
  movq 56(%rsp), %rax
  movl 8(%r15,%rax,4), %eax
  leal (%rax,%rax), %ecx
  andl $65520, %ecx
  movq %rax, 335478784(%r14,%rcx)
  movq %rbx, 335478792(%r14,%rcx)⸩

/-- `inst_lr__pin:` (17 instructions). -/
def t10 : Program := ⸨prog|
inst_lr__pin:
  movq %rbx, 0(%rsp)
  movq 56(%rsp), %rax
  movq %rax, 24(%rsp)
  subq %r15, %r11
  subq $16, %r11
  shrq $2, %r11
  shlq $32, %r11
  orq %r10, %r11
  movq %r11, 16(%rsp)
  movq 48(%rsp), %rdx
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  xorl %ebp, %ebp
  movq %rsp, %r12
  addl $65536, 3640(%r14)
  jae inst_lr__num
  callq inst_rev_n_clear⸩

/-- `inst_lr__num:` (22 instructions). -/
def t11 : Program := ⸨prog|
inst_lr__num:
  movl 3640(%r14), %r13d
  shlq $32, %r13
  callq inst_lr_go
  movq 64(%rsp), %rcx
  testq %rcx, %rcx
  je inst_lr__out
  movq 72(%rsp), %rdx
  movq %rdx, (%rcx)
  movq 120(%rsp), %rdx
  movq %rdx, 8(%rcx)
  movq 112(%rsp), %rdx
  movq %rdx, 16(%rcx)
  movq 104(%rsp), %rdx
  movq %rdx, 24(%rcx)
  movq 96(%rsp), %rdx
  movq %rdx, 40(%rcx)
  movq 88(%rsp), %rdx
  movq %rdx, 48(%rcx)
  movq 80(%rsp), %rdx
  movq %rdx, 56(%rcx)
  movl %eax, %eax
  movq %rax, 32(%rcx)⸩

/-- `inst_lr__out:` (6 instructions). -/
def t12 : Program := ⸨prog|
inst_lr__out:
  addq $136, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `inst_lr__nopool:` (2 instructions). -/
def t13 : Program := ⸨prog|
inst_lr__nopool:
  xorl %ebx, %ebx
  jmp inst_lr__pin⸩

/-- `inst_lr__two:` (9 instructions). -/
def t14 : Program := ⸨prog|
inst_lr__two:
  movq 32(%rsp), %rdi
  movq 56(%rsp), %rsi
  callq wm_lv
  movl %eax, %edi
  movq 40(%rsp), %rsi
  movq 48(%rsp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  jmp inst_lr__out⸩

/-- `inst_lr`. -/
def code_inst_lr : Program :=
  t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7a ++ t7 ++ t8 ++ t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14

end ConLecheX86.F2.Prove.Walk.LrTopCode
