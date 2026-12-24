import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.RangeCodeF3

/-- `inst_rev_range_c:` (3 instructions). -/
def q0 : Program := ⸨prog|
inst_rev_range_c:
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq %rcx, %r8
  jbe inst_low__lo⸩

/-- `inst_rev_range_c__go:` (2 instructions). -/
def q1 : Program := ⸨prog|
inst_rev_range_c__go:
  cmpb $80, 1(%r15,%rdi,4)
  jb inst_low⸩

def q1k : Program := ⸨prog|
inst_rev_range_c__kept:
  leaq -1(%rdx), %r8
  cmpq $3, %r8
  ja inst_rev_range_c__kb
  leaq (%rdx,%rcx,8), %r10
  shlq $32, %r10
  orq %rdi, %r10
  xorl %eax, %eax
  movl -4(%rsi), %r11d
  cmpq $2, %rdx
  jb inst_rev_range_c__ima
  movq -8(%rsi), %r11
  cmpq $3, %rdx
  jb inst_rev_range_c__ima
  movl -12(%rsi), %eax
  je inst_rev_range_c__ima
  movq -16(%rsi), %rax⸩

/-- `inst_rev_range_c__ima:` (20 instructions). -/
def q2 : Program := ⸨prog|
inst_rev_range_c__ima:
  imulq $1821285621, %r10, %r9
  addq %r11, %r9
  imulq $1821285621, %r9, %r9
  addq %rax, %r9
  movl %r9d, %r8d
  imulq $-1640531535, %r9, %r9
  shrq $37, %r9
  andq 3616(%r14), %r9
  cmpb %r8b, 276828160(%r14,%r9)
  jne inst_rev_range_c__imtag
  shlq $5, %r9
  addq 920(%r14), %r9
  cmpq %r10, (%r9)
  jne inst_rev_range_c__imobs
  cmpq %r11, 8(%r9)
  jne inst_rev_range_c__imobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_c__imobs
  movq 24(%r9), %rax
  retq⸩

/-- `inst_rev_range_c__imtag:` (3 instructions). -/
def q3t : Program := ⸨prog|
inst_rev_range_c__imtag:
  movb %r8b, 276828160(%r14,%r9)
  shlq $5, %r9
  addq 920(%r14), %r9⸩

/-- `inst_rev_range_c__imobs:` (3 instructions). -/
def q3 : Program := ⸨prog|
inst_rev_range_c__imobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq %rax, 16(%r9)⸩

/-- `inst_rev_range_c__imrun:` (18 instructions). -/
def q4 : Program := ⸨prog|
inst_rev_range_c__imrun:
  leaq 4096(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  movq %r9, 3584(%r14)
  pushq %rbp
  movq %rcx, %rbp
  movzwl 2(%r15,%rdi,4), %r8d
  subq %rcx, %r8
  cmpq %rdx, %r8
  ja inst_rev_range_c__genm
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_c__mmplain
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %r13
  subq $8, %rsp
  addl $65536, 3640(%r14)
  jb inst_rev_range_c__mmwrap⸩

/-- `inst_rev_range_c__mmrun:` (12 instructions). -/
def q5 : Program := ⸨prog|
inst_rev_range_c__mmrun:
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  imulq $40503, %rbp, %rcx
  subq %rcx, %r13
  callq wk_walk_n
  addq $8, %rsp
  popq %r13
  popq %rbp
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst_rev_range_c__mmwrap:` (5 instructions). -/
def q6 : Program := ⸨prog|
inst_rev_range_c__mmwrap:
  addq $16, %rsp
  callq wk_clear
  pushq %r13
  subq $8, %rsp
  jmp inst_rev_range_c__mmrun⸩

/-- `inst_rev_range_c__genm:` (12 instructions). -/
def q6g : Program := ⸨prog|
inst_rev_range_c__genm:
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rcx
  movl $1, 3644(%r14)
  callq inst_rev_n_old
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp
  jmp inst_rev_range_c__mmret⸩

/-- `inst_rev_range_c__mmplain:` (5 instructions). -/
def q7 : Program := ⸨prog|
inst_rev_range_c__mmplain:
  movq %r12, 448(%r14)
  leaq (%rsi,%rcx,4), %r12
  callq inst_rev_go_p
  movq 448(%r14), %r12
  popq %rbp⸩

/-- `inst_rev_range_c__mmret:` (3 instructions). -/
def q8 : Program := ⸨prog|
inst_rev_range_c__mmret:
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst_rev_range_c__kb:` (11 instructions). -/
def q9 : Program := ⸨prog|
inst_rev_range_c__kb:
  cmpq $11, %r8
  ja inst_rev_range_c__kl
  leaq (%rdx,%rcx,8), %r10
  shlq $32, %r10
  orq %rdi, %r10
  movq -8(%rsi), %r11
  movq -16(%rsi), %rax
  movl -20(%rsi), %r8d
  cmpq $5, %rdx
  je inst_rev_range_c__kba
  movq -24(%rsi), %r8⸩

/-- `inst_rev_range_c__kba:` (27 instructions). -/
def q10 : Program := ⸨prog|
inst_rev_range_c__kba:
  imulq $1821285621, %r10, %r9
  addq %r11, %r9
  imulq $1821285621, %r9, %r9
  addq %rax, %r9
  imulq $1821285621, %r9, %r9
  addq %r8, %r9
  movl %r9d, %edi
  imulq $-1640531535, %r9, %r9
  shrq $38, %r9
  andq 3624(%r14), %r9
  cmpb %dil, 277352448(%r14,%r9)
  jne inst_rev_range_c__kbtag
  movl %r10d, %edi
  shlq $6, %r9
  addq 3608(%r14), %r9
  cmpq %r10, (%r9)
  jne inst_rev_range_c__kbobs
  cmpq %r11, 8(%r9)
  jne inst_rev_range_c__kbobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_c__kbobs
  cmpq %r8, 24(%r9)
  jne inst_rev_range_c__kbobs
  cmpq $6, %rdx
  ja inst_rev_range_c__kc
  cmpq $0, 40(%r9)
  jne inst_rev_range_c__kzm4⸩

/-- `inst_rev_range_c__kz5:` (2 instructions). -/
def q11 : Program := ⸨prog|
inst_rev_range_c__kz5:
  cmpq $0, 48(%r9)
  jne inst_rev_range_c__kzm5⸩

/-- `inst_rev_range_c__kz6:` (2 instructions). -/
def q12 : Program := ⸨prog|
inst_rev_range_c__kz6:
  cmpq $0, 56(%r9)
  jne inst_rev_range_c__kzm6⸩

/-- `inst_rev_range_c__kchit:` (2 instructions). -/
def q13 : Program := ⸨prog|
inst_rev_range_c__kchit:
  movq 32(%r9), %rax
  retq⸩

/-- `inst_rev_range_c__kbtag:` (4 instructions). -/
def q14t : Program := ⸨prog|
inst_rev_range_c__kbtag:
  movb %dil, 277352448(%r14,%r9)
  movl %r10d, %edi
  shlq $6, %r9
  addq 3608(%r14), %r9⸩

/-- `inst_rev_range_c__kbobs:` (6 instructions). -/
def q14 : Program := ⸨prog|
inst_rev_range_c__kbobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq %rax, 16(%r9)
  movq %r8, 24(%r9)
  cmpq $6, %rdx
  ja inst_rev_range_c__kcobs⸩

/-- `inst_rev_range_c__kzm4:` (1 instructions). -/
def q15 : Program := ⸨prog|
inst_rev_range_c__kzm4:
  movq $0, 40(%r9)⸩

/-- `inst_rev_range_c__kzm5:` (1 instructions). -/
def q16 : Program := ⸨prog|
inst_rev_range_c__kzm5:
  movq $0, 48(%r9)⸩

/-- `inst_rev_range_c__kzm6:` (1 instructions). -/
def q17 : Program := ⸨prog|
inst_rev_range_c__kzm6:
  movq $0, 56(%r9)⸩

/-- `inst_rev_range_c__kcrun:` (2 instructions). -/
def q18 : Program := ⸨prog|
inst_rev_range_c__kcrun:
  leaq 8(%r9), %r9
  jmp inst_rev_range_c__imrun⸩

/-- `inst_rev_range_c__kc:` (4 instructions). -/
def q19 : Program := ⸨prog|
inst_rev_range_c__kc:
  movl -28(%rsi), %r8d
  cmpq $7, %rdx
  je inst_rev_range_c__kc4
  movq -32(%rsi), %r8⸩

/-- `inst_rev_range_c__kc4:` (8 instructions). -/
def q20 : Program := ⸨prog|
inst_rev_range_c__kc4:
  cmpq %r8, 40(%r9)
  jne inst_rev_range_c__kcm4
  cmpq $8, %rdx
  jbe inst_rev_range_c__kz5
  movl -36(%rsi), %r8d
  cmpq $9, %rdx
  je inst_rev_range_c__kc5
  movq -40(%rsi), %r8⸩

/-- `inst_rev_range_c__kc5:` (8 instructions). -/
def q21 : Program := ⸨prog|
inst_rev_range_c__kc5:
  cmpq %r8, 48(%r9)
  jne inst_rev_range_c__kcm5
  cmpq $10, %rdx
  jbe inst_rev_range_c__kz6
  movl -44(%rsi), %r8d
  cmpq $11, %rdx
  je inst_rev_range_c__kc6
  movq -48(%rsi), %r8⸩

/-- `inst_rev_range_c__kc6:` (3 instructions). -/
def q22 : Program := ⸨prog|
inst_rev_range_c__kc6:
  cmpq %r8, 56(%r9)
  jne inst_rev_range_c__kcm6
  jmp inst_rev_range_c__kchit⸩

/-- `inst_rev_range_c__kcobs:` (4 instructions). -/
def q23 : Program := ⸨prog|
inst_rev_range_c__kcobs:
  movl -28(%rsi), %r8d
  cmpq $7, %rdx
  je inst_rev_range_c__kcm4
  movq -32(%rsi), %r8⸩

/-- `inst_rev_range_c__kcm4:` (7 instructions). -/
def q24 : Program := ⸨prog|
inst_rev_range_c__kcm4:
  movq %r8, 40(%r9)
  cmpq $8, %rdx
  jbe inst_rev_range_c__kzm5
  movl -36(%rsi), %r8d
  cmpq $9, %rdx
  je inst_rev_range_c__kcm5
  movq -40(%rsi), %r8⸩

/-- `inst_rev_range_c__kcm5:` (7 instructions). -/
def q25 : Program := ⸨prog|
inst_rev_range_c__kcm5:
  movq %r8, 48(%r9)
  cmpq $10, %rdx
  jbe inst_rev_range_c__kzm6
  movl -44(%rsi), %r8d
  cmpq $11, %rdx
  je inst_rev_range_c__kcm6
  movq -48(%rsi), %r8⸩

/-- `inst_rev_range_c__kcm6:` (2 instructions). -/
def q26 : Program := ⸨prog|
inst_rev_range_c__kcm6:
  movq %r8, 56(%r9)
  jmp inst_rev_range_c__kcrun⸩

/-- `inst_rev_range_c__kl:` (30 instructions). -/
def q26l : Program := ⸨prog|
inst_rev_range_c__kl:
  cmpq $31, %r8
  ja inst_rev_range_c__base
  testq %rcx, %rcx
  jne inst_rev_range_c__base
  movq %rdx, %r10
  shlq $32, %r10
  orq %rdi, %r10
  movq %rdx, %r11
  negq %r11
  movq (%rsi,%r11,4), %rax
  imulq $1821285621, %r10, %r9
  addq -8(%rsi), %r9
  imulq $1821285621, %r9, %r9
  addq -16(%rsi), %r9
  imulq $1821285621, %r9, %r9
  addq -24(%rsi), %r9
  imulq $1821285621, %r9, %r9
  addq %rax, %r9
  imulq $-1640531535, %r9, %r9
  shrq $54, %r9
  leaq (%r9,%r9,8), %r9
  shlq $4, %r9
  leaq 2490368(%r14,%r9), %r9
  shrq %r8
  movq %r8, %r11
  negq %r11
  cmpq %r10, (%r9)
  jne inst_rev_range_c__klobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_c__klobs⸩

/-- `inst_rev_range_c__klcmp:` (7 instructions). -/
def q26m : Program := ⸨prog|
inst_rev_range_c__klcmp:
  movq (%rsi,%r11,8), %rax
  cmpq %rax, 144(%r9,%r11,8)
  jne inst_rev_range_c__klput
  addq $1, %r11
  jne inst_rev_range_c__klcmp
  movq 8(%r9), %rax
  retq⸩

/-- `inst_rev_range_c__klobs:` (2 instructions). -/
def q26o : Program := ⸨prog|
inst_rev_range_c__klobs:
  movq %r10, (%r9)
  movq %rax, 16(%r9)⸩

/-- `inst_rev_range_c__klput:` (6 instructions). -/
def q26p : Program := ⸨prog|
inst_rev_range_c__klput:
  movq (%rsi,%r11,8), %rax
  movq %rax, 144(%r9,%r11,8)
  addq $1, %r11
  jne inst_rev_range_c__klput
  leaq -16(%r9), %r9
  jmp inst_rev_range_c__imrun⸩

/-- `inst_rev_range_c__base:` (21 instructions). -/
def q27 : Program := ⸨prog|
inst_rev_range_c__base:
  testq %rdx, %rdx
  je inst_rev_range_c__ret0
  leaq 4096(%rsp), %r8
  cmpq 56(%r14), %r8
  jb cl_exhausted
  pushq %rbp
  movq %rcx, %rbp
  movzwl 2(%r15,%rdi,4), %r8d
  cmpl $65535, %r8d
  je inst_rev_range_c__gen
  subq %rcx, %r8
  cmpq %rdx, %r8
  ja inst_rev_range_c__gen
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_c__plain
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %r13
  subq $8, %rsp
  addl $65536, 3640(%r14)
  jb inst_rev_range_c__wrap⸩

/-- `inst_rev_range_c__run:` (10 instructions). -/
def q28 : Program := ⸨prog|
inst_rev_range_c__run:
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  imulq $40503, %rbp, %rcx
  subq %rcx, %r13
  callq wk_walk_n
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- `inst_rev_range_c__wrap:` (5 instructions). -/
def q29 : Program := ⸨prog|
inst_rev_range_c__wrap:
  addq $16, %rsp
  callq wk_clear
  pushq %r13
  subq $8, %rsp
  jmp inst_rev_range_c__run⸩

/-- `inst_rev_range_c__gen:` (12 instructions). -/
def q29g : Program := ⸨prog|
inst_rev_range_c__gen:
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %r13
  subq $8, %rsp
  movq %rdx, %rcx
  movl $1, 3644(%r14)
  callq inst_rev_n_old
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- `inst_rev_range_c__plain:` (5 instructions). -/
def q30 : Program := ⸨prog|
inst_rev_range_c__plain:
  movq %r12, 448(%r14)
  leaq (%rsi,%rcx,4), %r12
  callq inst_rev_go_p
  movq 448(%r14), %r12
  popq %rbp⸩

/-- `inst_rev_range_c__ret:` (1 instructions). -/
def q31 : Program := ⸨prog|
inst_rev_range_c__ret:
  retq⸩

def q32 : Program := ⸨prog|
inst_rev_range_c__ret0:
  movl %edi, %eax
  retq
  movl $0, %eax
  xorl %eax, %eax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  xorl %eax, %eax
  xorl %eax, %eax
  xorl %eax, %eax⸩

/-- The blocks of `inst_rev_range_c`. -/
def code_inst_rev_range_c : Program := q0 ++ q1 ++ q1k ++ q2 ++ q3t ++ q3 ++ q4 ++ q5 ++ q6 ++ q6g ++ q7 ++ q8 ++ q9 ++ q10 ++ q11 ++ q12 ++ q13 ++ q14t ++ q14 ++ q15 ++ q16 ++ q17 ++ q18 ++ q19 ++ q20 ++ q21 ++ q22 ++ q23 ++ q24 ++ q25 ++ q26 ++ q26l ++ q26m ++ q26o ++ q26p ++ q27 ++ q28 ++ q29 ++ q29g ++ q30 ++ q31 ++ q32

end ConLecheX86.F2.Prove.Kept.RangeCodeF3
