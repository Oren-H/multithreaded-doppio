import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Kept.RangeCodeF3

/-- `inst_rev_range_m:` (3 instructions). -/
def q0 : Program := ⸨prog|
inst_rev_range_m:
  movzwl 2(%r15,%rdi,4), %r8d
  cmpq %rcx, %r8
  jbe inst_rev_range_m__lo⸩

/-- `inst_rev_range_m__go:` (16 instructions). -/
def q1 : Program := ⸨prog|
inst_rev_range_m__go:
  leaq -1(%rdx), %r8
  cmpq $3, %r8
  ja inst_rev_range_m__kb
  leaq (%rdx,%rcx,8), %r10
  shlq $32, %r10
  orq %rdi, %r10
  xorl %eax, %eax
  movl -4(%rsi), %r11d
  cmpq $2, %rdx
  jb inst_rev_range_m__ima
  movq -8(%rsi), %r11
  cmpq $3, %rdx
  jb inst_rev_range_m__ima
  movl -12(%rsi), %eax
  je inst_rev_range_m__ima
  movq -16(%rsi), %rax⸩

/-- `inst_rev_range_m__ima:` (20 instructions). -/
def q2 : Program := ⸨prog|
inst_rev_range_m__ima:
  imulq $1821285621, %r10, %r9
  addq %r11, %r9
  imulq $1821285621, %r9, %r9
  addq %rax, %r9
  movl %r9d, %r8d
  imulq $-1640531535, %r9, %r9
  shrq $37, %r9
  andq 3616(%r14), %r9
  cmpb %r8b, 278921216(%r14,%r9)
  jne inst_rev_range_m__imtag
  shlq $5, %r9
  addq 920(%r14), %r9
  cmpq %r10, (%r9)
  jne inst_rev_range_m__imobs
  cmpq %r11, 8(%r9)
  jne inst_rev_range_m__imobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_m__imobs
  movq 24(%r9), %rax
  retq⸩

/-- `inst_rev_range_m__imtag:` (3 instructions). -/
def q3t : Program := ⸨prog|
inst_rev_range_m__imtag:
  movb %r8b, 278921216(%r14,%r9)
  shlq $5, %r9
  addq 920(%r14), %r9⸩

/-- `inst_rev_range_m__imobs:` (3 instructions). -/
def q3 : Program := ⸨prog|
inst_rev_range_m__imobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq %rax, 16(%r9)⸩

/-- `inst_rev_range_m__imrun:` (17 instructions). -/
def q4 : Program := ⸨prog|
inst_rev_range_m__imrun:
  movq %r9, 3584(%r14)
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %rbp
  movq %rcx, %rbp
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_m__mmplain
  movq %rdx, %r8
  shlq $48, %r8
  movq %rbp, %r9
  shlq $32, %r9
  orq %r9, %r8
  movq %r8, 3840(%r14)
  pushq %r13
  subq $8, %rsp
  addl $1, 532(%r14)
  jb inst_rev_range_m__mmwrap⸩

/-- `inst_rev_range_m__mmrun:` (8 instructions). -/
def q5 : Program := ⸨prog|
inst_rev_range_m__mmrun:
  movl 532(%r14), %r13d
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst_rev_range_m__mmwrap:` (2 instructions). -/
def q6 : Program := ⸨prog|
inst_rev_range_m__mmwrap:
  callq walk_wrap
  jmp inst_rev_range_m__mmrun⸩

/-- `inst_rev_range_m__mmplain:` (2 instructions). -/
def q7 : Program := ⸨prog|
inst_rev_range_m__mmplain:
  callq inst_rev_go_p
  popq %rbp⸩

/-- `inst_rev_range_m__mmret:` (3 instructions). -/
def q8 : Program := ⸨prog|
inst_rev_range_m__mmret:
  movq 3584(%r14), %r8
  movq %rax, 24(%r8)
  retq⸩

/-- `inst_rev_range_m__kb:` (11 instructions). -/
def q9 : Program := ⸨prog|
inst_rev_range_m__kb:
  cmpq $11, %r8
  ja inst_rev_range_m__kl
  leaq (%rdx,%rcx,8), %r10
  shlq $32, %r10
  orq %rdi, %r10
  movq -8(%rsi), %r11
  movq -16(%rsi), %rax
  movl -20(%rsi), %r8d
  cmpq $5, %rdx
  je inst_rev_range_m__kba
  movq -24(%rsi), %r8⸩

/-- `inst_rev_range_m__kba:` (27 instructions). -/
def q10 : Program := ⸨prog|
inst_rev_range_m__kba:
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
  cmpb %dil, 279445504(%r14,%r9)
  jne inst_rev_range_m__kbtag
  movl %r10d, %edi
  shlq $6, %r9
  addq 3608(%r14), %r9
  cmpq %r10, (%r9)
  jne inst_rev_range_m__kbobs
  cmpq %r11, 8(%r9)
  jne inst_rev_range_m__kbobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_m__kbobs
  cmpq %r8, 24(%r9)
  jne inst_rev_range_m__kbobs
  cmpq $6, %rdx
  ja inst_rev_range_m__kc
  cmpq $0, 40(%r9)
  jne inst_rev_range_m__kzm4⸩

/-- `inst_rev_range_m__kz5:` (2 instructions). -/
def q11 : Program := ⸨prog|
inst_rev_range_m__kz5:
  cmpq $0, 48(%r9)
  jne inst_rev_range_m__kzm5⸩

/-- `inst_rev_range_m__kz6:` (2 instructions). -/
def q12 : Program := ⸨prog|
inst_rev_range_m__kz6:
  cmpq $0, 56(%r9)
  jne inst_rev_range_m__kzm6⸩

/-- `inst_rev_range_m__kchit:` (2 instructions). -/
def q13 : Program := ⸨prog|
inst_rev_range_m__kchit:
  movq 32(%r9), %rax
  retq⸩

/-- `inst_rev_range_m__kbtag:` (4 instructions). -/
def q14t : Program := ⸨prog|
inst_rev_range_m__kbtag:
  movb %dil, 279445504(%r14,%r9)
  movl %r10d, %edi
  shlq $6, %r9
  addq 3608(%r14), %r9⸩

/-- `inst_rev_range_m__kbobs:` (6 instructions). -/
def q14 : Program := ⸨prog|
inst_rev_range_m__kbobs:
  movq %r10, (%r9)
  movq %r11, 8(%r9)
  movq %rax, 16(%r9)
  movq %r8, 24(%r9)
  cmpq $6, %rdx
  ja inst_rev_range_m__kcobs⸩

/-- `inst_rev_range_m__kzm4:` (1 instructions). -/
def q15 : Program := ⸨prog|
inst_rev_range_m__kzm4:
  movq $0, 40(%r9)⸩

/-- `inst_rev_range_m__kzm5:` (1 instructions). -/
def q16 : Program := ⸨prog|
inst_rev_range_m__kzm5:
  movq $0, 48(%r9)⸩

/-- `inst_rev_range_m__kzm6:` (1 instructions). -/
def q17 : Program := ⸨prog|
inst_rev_range_m__kzm6:
  movq $0, 56(%r9)⸩

/-- `inst_rev_range_m__kcrun:` (2 instructions). -/
def q18 : Program := ⸨prog|
inst_rev_range_m__kcrun:
  leaq 8(%r9), %r9
  jmp inst_rev_range_m__imrun⸩

/-- `inst_rev_range_m__kc:` (4 instructions). -/
def q19 : Program := ⸨prog|
inst_rev_range_m__kc:
  movl -28(%rsi), %r8d
  cmpq $7, %rdx
  je inst_rev_range_m__kc4
  movq -32(%rsi), %r8⸩

/-- `inst_rev_range_m__kc4:` (8 instructions). -/
def q20 : Program := ⸨prog|
inst_rev_range_m__kc4:
  cmpq %r8, 40(%r9)
  jne inst_rev_range_m__kcm4
  cmpq $8, %rdx
  jbe inst_rev_range_m__kz5
  movl -36(%rsi), %r8d
  cmpq $9, %rdx
  je inst_rev_range_m__kc5
  movq -40(%rsi), %r8⸩

/-- `inst_rev_range_m__kc5:` (8 instructions). -/
def q21 : Program := ⸨prog|
inst_rev_range_m__kc5:
  cmpq %r8, 48(%r9)
  jne inst_rev_range_m__kcm5
  cmpq $10, %rdx
  jbe inst_rev_range_m__kz6
  movl -44(%rsi), %r8d
  cmpq $11, %rdx
  je inst_rev_range_m__kc6
  movq -48(%rsi), %r8⸩

/-- `inst_rev_range_m__kc6:` (3 instructions). -/
def q22 : Program := ⸨prog|
inst_rev_range_m__kc6:
  cmpq %r8, 56(%r9)
  jne inst_rev_range_m__kcm6
  jmp inst_rev_range_m__kchit⸩

/-- `inst_rev_range_m__kcobs:` (4 instructions). -/
def q23 : Program := ⸨prog|
inst_rev_range_m__kcobs:
  movl -28(%rsi), %r8d
  cmpq $7, %rdx
  je inst_rev_range_m__kcm4
  movq -32(%rsi), %r8⸩

/-- `inst_rev_range_m__kcm4:` (7 instructions). -/
def q24 : Program := ⸨prog|
inst_rev_range_m__kcm4:
  movq %r8, 40(%r9)
  cmpq $8, %rdx
  jbe inst_rev_range_m__kzm5
  movl -36(%rsi), %r8d
  cmpq $9, %rdx
  je inst_rev_range_m__kcm5
  movq -40(%rsi), %r8⸩

/-- `inst_rev_range_m__kcm5:` (7 instructions). -/
def q25 : Program := ⸨prog|
inst_rev_range_m__kcm5:
  movq %r8, 48(%r9)
  cmpq $10, %rdx
  jbe inst_rev_range_m__kzm6
  movl -44(%rsi), %r8d
  cmpq $11, %rdx
  je inst_rev_range_m__kcm6
  movq -48(%rsi), %r8⸩

/-- `inst_rev_range_m__kcm6:` (2 instructions). -/
def q26 : Program := ⸨prog|
inst_rev_range_m__kcm6:
  movq %r8, 56(%r9)
  jmp inst_rev_range_m__kcrun⸩

/-- `inst_rev_range_m__kl:` (29 instructions). -/
def q26l : Program := ⸨prog|
inst_rev_range_m__kl:
  cmpq $31, %r8
  ja inst_rev_range_m__base
  testq %rcx, %rcx
  jne inst_rev_range_m__base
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
  jne inst_rev_range_m__klobs
  cmpq %rax, 16(%r9)
  jne inst_rev_range_m__klobs⸩

/-- `inst_rev_range_m__klcmp:` (7 instructions). -/
def q26m : Program := ⸨prog|
inst_rev_range_m__klcmp:
  movq (%rsi,%r11,8), %rax
  cmpq %rax, 144(%r9,%r11,8)
  jne inst_rev_range_m__klput
  addq $1, %r11
  jne inst_rev_range_m__klcmp
  movq 8(%r9), %rax
  retq⸩

/-- `inst_rev_range_m__klobs:` (2 instructions). -/
def q26o : Program := ⸨prog|
inst_rev_range_m__klobs:
  movq %r10, (%r9)
  movq %rax, 16(%r9)⸩

/-- `inst_rev_range_m__klput:` (6 instructions). -/
def q26p : Program := ⸨prog|
inst_rev_range_m__klput:
  movq (%rsi,%r11,8), %rax
  movq %rax, 144(%r9,%r11,8)
  addq $1, %r11
  jne inst_rev_range_m__klput
  leaq -16(%r9), %r9
  jmp inst_rev_range_m__imrun⸩

/-- `inst_rev_range_m__base:` (11 instructions). -/
def q27 : Program := ⸨prog|
inst_rev_range_m__base:
  testq %rdx, %rdx
  je inst_rev_range_m__ret0
  movq %rsi, 448(%r14)
  movq %rdx, 456(%r14)
  pushq %rbp
  movq %rcx, %rbp
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_range_m__plain
  movq %rdx, %r8
  cmpq $65536, %rdx
  jb inst_rev_range_m__key
  xorl %r8d, %r8d⸩

/-- `inst_rev_range_m__key:` (10 instructions). -/
def q27k : Program := ⸨prog|
inst_rev_range_m__key:
  shlq $48, %r8
  movq %rbp, %r9
  shlq $32, %r9
  orq %r9, %r8
  movq %r8, 3840(%r14)
  pushq %r13
  subq $8, %rsp
  addl $1, 532(%r14)
  jb inst_rev_range_m__wrap⸩

/-- `inst_rev_range_m__run:` (6 instructions). -/
def q28 : Program := ⸨prog|
inst_rev_range_m__run:
  movl 532(%r14), %r13d
  callq inst_rev_go_m
  addq $8, %rsp
  popq %r13
  popq %rbp
  retq⸩

/-- `inst_rev_range_m__wrap:` (2 instructions). -/
def q29 : Program := ⸨prog|
inst_rev_range_m__wrap:
  callq walk_wrap
  jmp inst_rev_range_m__run⸩

/-- `inst_rev_range_m__plain:` (2 instructions). -/
def q30 : Program := ⸨prog|
inst_rev_range_m__plain:
  callq inst_rev_go_p
  popq %rbp⸩

/-- `inst_rev_range_m__ret:` (1 instructions). -/
def q31 : Program := ⸨prog|
inst_rev_range_m__ret:
  retq⸩

/-- `inst_rev_range_m__ret0:` (2 instructions). -/
def q32 : Program := ⸨prog|
inst_rev_range_m__ret0:
  movl %edi, %eax
  retq⸩

/-- `inst_rev_range_m__lo:` (5 instructions). -/
def q33 : Program := ⸨prog|
inst_rev_range_m__lo:
  cmpq $65535, %r8
  jb inst_rev_range_m__ret0
  testq %rdx, %rdx
  je inst_rev_range_m__ret0
  jmp cl_exhausted⸩

/-- The blocks of `inst_rev_range_m`. -/
def code_inst_rev_range_m : Program := q0 ++ q1 ++ q2 ++ q3t ++ q3 ++ q4 ++ q5 ++ q6 ++ q7 ++ q8 ++ q9 ++ q10 ++ q11 ++ q12 ++ q13 ++ q14t ++ q14 ++ q15 ++ q16 ++ q17 ++ q18 ++ q19 ++ q20 ++ q21 ++ q22 ++ q23 ++ q24 ++ q25 ++ q26 ++ q26l ++ q26m ++ q26o ++ q26p ++ q27 ++ q27k ++ q28 ++ q29 ++ q30 ++ q31 ++ q32 ++ q33

end ConLecheX86.F2.Prove.Kept.RangeCodeF3
