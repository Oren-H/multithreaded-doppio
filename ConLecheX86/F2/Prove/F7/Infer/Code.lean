import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.InferE
open_if_ns ConLecheX86.Prove.F7.InferE ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer:` (13 instructions). -/
def b0 : Program := ⸨prog|
infer:
  subq $1, 64(%r14)
  jbe cl_exhausted
  movzbl 1240(%r14), %eax
  orl %esi, %eax
  jne infer__gslow
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe infer__t1m
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je infer__gmiss
  retq⸩

/-- `infer__t1m:` (11 instructions). -/
def b1 : Program := ⸨prog|
infer__t1m:
  movl %edi, %eax
  shrl $6, %eax
  movl -268435456(%r15,%rax,4), %eax
  movl %edi, %ecx
  shrl %ecx
  shrl %cl, %eax
  testb $1, %al
  je infer__t1no
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx⸩

/-- `infer__probe:` (14 instructions). -/
def b2 : Program := ⸨prog|
infer__probe:
  movq (%rcx,%rax), %r8
  testq %r8, %r8
  je infer__gmiss
  cmpl %edi, %r8d
  je infer__t1hit
  addq $8, %rax
  testb $127, %al
  jne infer__probe
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $8, %rsp
  callq kr_far_t1m
  addq $8, %rsp
  jmp infer__probe⸩

/-- `infer__t1hit:` (4 instructions). -/
def b3 : Program := ⸨prog|
infer__t1hit:
  movq %r8, %rax
  shrq $32, %rax
  je infer__gmiss
  retq⸩

/-- `infer__t1no:` (4 instructions). -/
def b3n : Program := ⸨prog|
infer__t1no:
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx
  prefetcht0 (%rcx,%rax)⸩

/-- `infer__gmiss:` (2 instructions). -/
def b3g : Program := ⸨prog|
infer__gmiss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `infer__miss:` (14 instructions). -/
def b4 : Program := ⸨prog|
infer__miss:
  cmpq $0, 536(%r14)
  jne infer__slow
  pushq %rbx
  movl %edi, %ebx
  callq infer_body
  testl $1024, 0(%r15,%rbx,4)
  jne infer__putc
  movzbl 0(%r15,%rbx,4), %ecx
  subl $5, %ecx
  cmpl $2, %ecx
  jbe infer__pt1m
  movl %eax, 16(%r15,%rbx,4)
  popq %rbx
  retq⸩

/-- `infer__pt1m:` (3 instructions). -/
def b4p0 : Program := ⸨prog|
infer__pt1m:
  leaq 5120(,%rbx,4), %rdx
  andq 1544(%r14), %rdx
  movq 1536(%r14), %r8⸩

/-- `infer__pprobe:` (14 instructions). -/
def b4p1 : Program := ⸨prog|
infer__pprobe:
  movq (%r8,%rdx), %rcx
  testq %rcx, %rcx
  je infer__pnew
  cmpl %ebx, %ecx
  je infer__pstore
  addq $8, %rdx
  testb $127, %dl
  jne infer__pprobe
  movl %eax, %esi
  movl %ebx, %edi
  callq kr_far_t1m
  movq %rax, %rdx
  movl %esi, %eax
  jmp infer__pprobe⸩

/-- `infer__pnew:` (5 instructions). -/
def b4p2 : Program := ⸨prog|
infer__pnew:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae infer__pdone
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `infer__pstore:` (11 instructions). -/
def b4p3 : Program := ⸨prog|
infer__pstore:
  movl %ebx, %r10d
  shrl $6, %r10d
  movl %ebx, %ecx
  shrl %ecx
  movl $1, %r9d
  shll %cl, %r9d
  orl %r9d, -268435456(%r15,%r10,4)
  movl %eax, %ecx
  shlq $32, %rcx
  orq %rbx, %rcx
  movq %rcx, (%r8,%rdx)⸩

/-- `infer__pdone:` (2 instructions). -/
def b4p4 : Program := ⸨prog|
infer__pdone:
  popq %rbx
  retq⸩

/-- `infer__putc:` (7 instructions). -/
def b4c : Program := ⸨prog|
infer__putc:
  movl %ebx, %edi
  movl %eax, %esi
  movl %eax, %ebx
  callq kr_type_put
  movl %ebx, %eax
  popq %rbx
  retq⸩

/-- `infer__bcall:` (6 instructions). -/
def b5 : Program := ⸨prog|
infer__bcall:
  callq infer_body
  movl %eax, %ebp
  movl %ebx, %edi
  movl %eax, %esi
  callq kr_type_put
  movl %ebp, %eax⸩

/-- `infer__out:` (4 instructions). -/
def b6 : Program := ⸨prog|
infer__out:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `infer__gslow:` (2 instructions). -/
def b6g : Program := ⸨prog|
infer__gslow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `infer__slow:` (14 instructions). -/
def b7 : Program := ⸨prog|
infer__slow:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movq %rdx, %r12
  testl %esi, %esi
  jne infer__io
  callq kr_type_get
  testl %eax, %eax
  jne infer__out
  movl %ebx, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  jmp infer__bcall⸩

/-- `infer__io:` (15 instructions). -/
def b8 : Program := ⸨prog|
infer__io:
  movl $1, %esi
  callq kr_x_get
  testl %eax, %eax
  jne infer__out
  movl %ebx, %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer_body
  movl %eax, %ebp
  movl %ebx, %edi
  movl $1, %esi
  movl %eax, %edx
  callq kr_x_put
  movl %ebp, %eax
  jmp infer__out⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b3n ++ b3g ++ b4 ++ b4p0 ++ b4p1 ++ b4p2 ++ b4p3 ++ b4p4 ++ b4c ++ b5 ++ b6 ++ b6g ++ b7 ++ b8

end ConLecheX86.F2.Prove.F7.InferE

namespace ConLecheX86.F2.Prove.F7.InferNio

/-- `infer_nio:` (12 instructions). -/
def b0 : Program := ⸨prog|
infer_nio:
  subq $1, 64(%r14)
  jbe cl_exhausted
  cmpb $0, 1240(%r14)
  jne infer_nio__slow
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe infer_nio__t1m
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je infer_nio__miss
  retq⸩

/-- `infer_nio__t1m:` (11 instructions). -/
def b1 : Program := ⸨prog|
infer_nio__t1m:
  movl %edi, %eax
  shrl $6, %eax
  movl -268435456(%r15,%rax,4), %eax
  movl %edi, %ecx
  shrl %ecx
  shrl %cl, %eax
  testb $1, %al
  je infer_nio__t1no
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx⸩

/-- `infer_nio__probe:` (14 instructions). -/
def b2 : Program := ⸨prog|
infer_nio__probe:
  movq (%rcx,%rax), %r8
  cmpl %edi, %r8d
  je infer_nio__t1hit
  testq %r8, %r8
  je infer_nio__miss
  addq $8, %rax
  testb $127, %al
  jne infer_nio__probe
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $8, %rsp
  callq kr_far_t1m
  addq $8, %rsp
  jmp infer_nio__probe⸩

/-- `infer_nio__t1hit:` (4 instructions). -/
def b3 : Program := ⸨prog|
infer_nio__t1hit:
  movq %r8, %rax
  shrq $32, %rax
  je infer_nio__miss
  retq⸩

/-- `infer_nio__t1no:` (4 instructions). -/
def b3n : Program := ⸨prog|
infer_nio__t1no:
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx
  prefetcht0 (%rcx,%rax)⸩

/-- `infer_nio__miss:` (4 instructions). -/
def b4 : Program := ⸨prog|
infer_nio__miss:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__miss⸩

/-- `infer_nio__slow:` (4 instructions). -/
def b5 : Program := ⸨prog|
infer_nio__slow:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__slow⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b3n ++ b4 ++ b5

end ConLecheX86.F2.Prove.F7.InferNio

namespace ConLecheX86.F2.Prove.F7.InferNioM

/-- `infer_nio_m:` (4 instructions): `infer_nio__miss`'s code as a function of its own. -/
def b0 : Program := ⸨prog|
infer_nio_m:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  xorl %esi, %esi
  jmp infer__miss⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.InferNioM

namespace ConLecheX86.F2.Prove.F7.InferBody
open_if_ns ConLecheX86.Prove.F7.InferBody ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_body:` (34 instructions). -/
def b0 : Program := ⸨prog|
infer_body:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movl %edi, %ebx
  movq %rdx, %r12
  movl %esi, %r13d
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $5, %eax
  je infer_body__app
  cmpl $4, %eax
  je infer_body__const
  cmpl $3, %eax
  je infer_body__sort
  cmpl $2, %eax
  je infer_body__fvar
  cmpl $7, %eax
  je infer_body__pi
  cmpl $6, %eax
  je infer_body__lam
  cmpl $8, %eax
  je infer_body__let
  cmpl $11, %eax
  je infer_body__proj
  cmpl $9, %eax
  je infer_body__natlit
  cmpl $10, %eax
  je infer_body__strlit
  cmpl $1, %eax
  je cl_decline
  jmp cl_exhausted⸩

/-- `infer_body__ret:` (6 instructions). -/
def b1 : Program := ⸨prog|
infer_body__ret:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `infer_body__sort:` (5 instructions). -/
def b2 : Program := ⸨prog|
infer_body__sort:
  movl 8(%r15,%rbx,4), %edi
  callq st_mk_lsucc
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__fvar:` (5 instructions). -/
def b3 : Program := ⸨prog|
infer_body__fvar:
  movl 8(%r15,%rbx,4), %eax
  cmpq %r12, %rax
  jb infer_body__fvin
  cmpq $536870912, %rax
  jb cl_reject⸩

/-- `infer_body__fvin:` (2 instructions). -/
def b3a : Program := ⸨prog|
infer_body__fvin:
  movl 12(%r15,%rbx,4), %eax
  jmp infer_body__ret⸩

/-- `infer_body__const:` (12 instructions). -/
def b4 : Program := ⸨prog|
infer_body__const:
  movl 8(%r15,%rbx,4), %edi
  callq env_find
  testq %rax, %rax
  je infer_body__unknown
  movl 12(%rax), %ecx
  movl (%rdx,%rcx,8), %ecx
  movl 12(%r15,%rbx,4), %esi
  cmpq 8(%r15,%rsi,4), %rcx
  jne cl_reject
  movl %ebx, %edi
  callq const_ty_at
  jmp infer_body__ret⸩

/-- `infer_body__unknown:` (4 instructions). -/
def b5 : Program := ⸨prog|
infer_body__unknown:
  movl 8(%r15,%rbx,4), %edi
  cmpl 8288(%r14), %edi
  je cl_decline
  jmp cl_reject⸩

/-- `infer_body__natlit:` (10 instructions). -/
def b6 : Program := ⸨prog|
infer_body__natlit:
  movl $1, %edi
  callq lit_ok
  testl %eax, %eax
  je cl_reject
  testl $2048, 0(%r15,%rbx,4)
  je infer_body__natres
  movq 32(%r15,%rbx,4), %rax
  shlq $3, %rax
  cmpq $134217728, %rax
  ja cl_reject⸩

/-- `infer_body__natres:` (2 instructions). -/
def b7 : Program := ⸨prog|
infer_body__natres:
  movl 8468(%r14), %eax
  jmp infer_body__ret⸩

/-- `infer_body__strlit:` (3 instructions). -/
def b8 : Program := ⸨prog|
infer_body__strlit:
  movq %rbx, %rdi
  callq lit_type
  jmp infer_body__ret⸩

/-- `infer_body__let:` (25 instructions). -/
def b9 : Program := ⸨prog|
infer_body__let:
  testl %r13d, %r13d
  jne infer_body__let_io
  movl 8(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %eax
  cmpl $3, %eax
  jne cl_reject
  movl 12(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movl 8(%r15,%rbx,4), %esi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 24(%r15,%rbx,4), %ecx
  cmpb $8, 0(%r15,%rcx,4)
  je infer_body__lets⸩

/-- `infer_body__let_io:` (9 instructions). -/
def b10 : Program := ⸨prog|
infer_body__let_io:
  movl 24(%r15,%rbx,4), %edi
  movl 12(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  jmp infer_body__ret⸩

/-- `infer_body__lets:` (1 instruction). -/
def b10n : Program := ⸨prog|
infer_body__lets:
  movl $1, %eax⸩

/-- `infer_body__lets_count:` (7 instructions). -/
def b10c : Program := ⸨prog|
infer_body__lets_count:
  cmpq $16777216, %rax
  ja infer_body__lets_counted
  cmpb $8, 0(%r15,%rcx,4)
  jne infer_body__lets_counted
  movl 24(%r15,%rcx,4), %ecx
  addq $1, %rax
  jmp infer_body__lets_count⸩

/-- `infer_body__lets_counted:` (17 instructions). -/
def b10d : Program := ⸨prog|
infer_body__lets_counted:
  leaq 47(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rdx
  subq 56(%r14), %rdx
  jb cl_exhausted
  cmpq %rcx, %rdx
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 32(%rsp), %rbp
  movq %rcx, -32(%rbp)
  movq %rax, -24(%rbp)
  movzwl 2(%r15,%rbx,4), %eax
  movq %rax, -8(%rbp)
  movl 12(%r15,%rbx,4), %eax
  movl %eax, 0(%rbp)
  movl 24(%r15,%rbx,4), %ebx
  movl $1, %r13d⸩

/-- `infer_body__lets_loop:` (9 instructions). -/
def b10l : Program := ⸨prog|
infer_body__lets_loop:
  cmpq -24(%rbp), %r13
  jae infer_body__lets_leaf
  movl 8(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  cmpq $0, -8(%rbp)
  jne infer_body__lets_ty_open
  callq inst_rev_range_c⸩

/-- `infer_body__lets_ty_put:` (18 instructions). -/
def n_lets_ty_put : Program := ⸨prog|
infer_body__lets_ty_put:
  movq %rax, -16(%rbp)
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %eax
  cmpl $3, %eax
  jne cl_reject
  movl 12(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  cmpq $0, -8(%rbp)
  jne infer_body__lets_val_open
  callq inst_rev_range_c⸩

/-- `infer_body__lets_val_put:` (14 instructions). -/
def n_lets_val_put : Program := ⸨prog|
infer_body__lets_val_put:
  movl %eax, (%rbp,%r13,4)
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq -16(%rbp), %rsi
  movq %r12, %rdx
  callq defeq
  testl %eax, %eax
  je cl_reject
  movl 24(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__lets_loop⸩

/-- `infer_body__lets_leaf:` (7 instructions). -/
def b10f : Program := ⸨prog|
infer_body__lets_leaf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  cmpq $0, -8(%rbp)
  jne infer_body__lets_end_open
  callq inst_rev_range_c⸩

/-- `infer_body__lets_end_put:` (7 instructions). -/
def n_lets_end_put : Program := ⸨prog|
infer_body__lets_end_put:
  movl %eax, %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movq -32(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__pi:` (3 instructions). -/
def b11 : Program := ⸨prog|
infer_body__pi:
  testl %r13d, %r13d
  jne infer_body__pi_io
  jmp infer_body__binders⸩

/-- `infer_body__lam:` (5 instructions): the wanted type `P` (the upper half of `rsi`, `0` for none) is kept at `24(%rsp)`. -/
def b12 : Program := ⸨prog|
infer_body__lam:
  testl %r13d, %r13d
  jne infer_body__lam_io
  shrq $32, %rsi
  movq %rsi, 24(%rsp)
  jmp infer_body__binders⸩

/-- `infer_body__bfar:` (17 instructions): the count of a nest of more than 64 binders. -/
def b12f : Program := ⸨prog|
infer_body__bfar:
  cmpq $16777216, %rax
  ja infer_body__bcounted
  movzbl 0(%r15,%rcx,4), %r8d
  cmpl %edx, %r8d
  jne infer_body__bcounted
  cmpw $0, 2(%r15,%rcx,4)
  jne infer_body__bfar_n
  movq %rax, 32(%rsp)
  movq %rcx, 40(%rsp)
  movl %ecx, %edi
  movq %r12, %rdx
  callq kr_type_get
  movq 0(%rsp), %rdx
  movq 40(%rsp), %rcx
  testl %eax, %eax
  movq 32(%rsp), %rax
  jne infer_body__bcounted⸩

/-- `infer_body__bfar_n:` (3 instructions). -/
def b12n : Program := ⸨prog|
infer_body__bfar_n:
  movl 8(%r15,%rcx,4), %ecx
  addq $1, %rax
  jmp infer_body__bfar⸩

/-- `infer_body__pi_io:` (36 instructions). -/
def b13 : Program := ⸨prog|
infer_body__pi_io:
  movl 4(%r15,%rbx,4), %edi
  movl $1, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, 0(%rsp)
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq ctx_open
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl $1, %esi
  leaq 1(%r12), %rdx
  callq infer
  movl %eax, %edi
  leaq 1(%r12), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movq 0(%rsp), %rdi
  movl 8(%r15,%rax,4), %esi
  callq st_mk_limax
  movl %eax, %edi
  callq st_mk_sort
  jmp infer_body__ret⸩

/-- `infer_body__lam_io:` (20 instructions). -/
def b14 : Program := ⸨prog|
infer_body__lam_io:
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq ctx_open
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %edi
  movl $1, %esi
  leaq 1(%r12), %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  movl $1, %edx
  callq ctx_close
  movl 4(%r15,%rbx,4), %edi
  movl %eax, %esi
  callq st_mk_pi
  jmp infer_body__ret⸩

/-- `infer_body__binders:` (21 instructions). -/
def b15 : Program := ⸨prog|
infer_body__binders:
  movq %rax, 0(%rsp)
  movl 4(%r15,%rbx,4), %edi
  xorl %esi, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, 8(%rsp)
  movq %r12, %rdi
  movl 4(%r15,%rbx,4), %esi
  xorl %edx, %edx
  callq ctx_open
  movq %rax, 16(%rsp)
  movq 0(%rsp), %rdx
  movl $1, %eax
  movl 8(%r15,%rbx,4), %ecx⸩

/-- `infer_body__bcount:` (8 instructions). -/
def b16 : Program := ⸨prog|
infer_body__bcount:
  cmpq $64, %rax
  ja infer_body__bfar
  movzbl 0(%r15,%rcx,4), %r8d
  cmpl %edx, %r8d
  jne infer_body__bcounted
  movl 8(%r15,%rcx,4), %ecx
  addq $1, %rax
  jmp infer_body__bcount⸩

/-- `infer_body__bcounted:` (25 instructions). -/
def b17 : Program := ⸨prog|
infer_body__bcounted:
  leaq 63(,%rax,8), %rcx
  andq $-16, %rcx
  movq %rax, %r11
  movq 8(%rsp), %r9
  movq 16(%rsp), %r10
  movq 24(%rsp), %rdi
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  leaq 48(%rsp), %rbp
  movq %rdi, -8(%rbp)
  movq %rcx, -48(%rbp)
  movq %r11, -40(%rbp)
  movq %rdx, -32(%rbp)
  movl %r10d, 0(%rbp)
  leaq (%rbp,%r11,4), %r11
  movl 4(%r15,%rbx,4), %r8d
  cmpl $7, %edx
  cmovel %r9d, %r8d
  movl %r8d, (%r11)
  movl 8(%r15,%rbx,4), %ebx
  movl $1, %r13d⸩

/-- `infer_body__bloop:` (34 instructions). -/
def b18 : Program := ⸨prog|
infer_body__bloop:
  cmpq -40(%rbp), %r13
  jae infer_body__bleaf
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, -24(%rbp)
  movl %eax, %edi
  xorl %esi, %esi
  leaq (%r12,%r13), %rdx
  callq infer
  movl %eax, %edi
  leaq (%r12,%r13), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %eax
  movq %rax, -16(%rbp)
  leaq (%r12,%r13), %rdi
  movq -24(%rbp), %rsi
  movq %r13, %rdx
  callq ctx_open
  movl %eax, (%rbp,%r13,4)
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl 4(%r15,%rbx,4), %edx
  cmpq $7, -32(%rbp)
  cmoveq -16(%rbp), %rdx
  movl %edx, (%rcx,%r13,4)
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__bloop⸩

/-- `infer_body__bleaf:` (14 instructions). -/
def b19 : Program := ⸨prog|
infer_body__bleaf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movl %eax, %edi
  xorl %esi, %esi
  leaq (%r12,%r13), %rdx
  callq infer
  cmpq $7, -32(%rbp)
  je infer_body__pileaf
  movq -8(%rbp), %rdi
  testq %rdi, %rdi
  jne infer_body__lwant⸩

/-- `infer_body__lclose:` (5 instructions). -/
def b19c : Program := ⸨prog|
infer_body__lclose:
  movl %eax, %edi
  movq %r12, %rsi
  movq %r13, %rdx
  callq ctx_close
  movl %eax, %ebx⸩

/-- `infer_body__lout:` (12 instructions). -/
def b20 : Program := ⸨prog|
infer_body__lout:
  subq $1, %r13
  jb infer_body__bdone
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl (%rcx,%r13,4), %edi
  testl $256, 0(%r15,%rdi,4)
  jne infer_body__lslow
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  je infer_body__lslow
  cmpq %r13, %rax
  jbe infer_body__lmk⸩

/-- `infer_body__lslow:` (6 instructions). -/
def b21 : Program := ⸨prog|
infer_body__lslow:
  movl (%rbp,%r13,4), %edi
  movl 12(%r15,%rdi,4), %edi
  movq %r12, %rsi
  movq %r13, %rdx
  callq ctx_close
  movl %eax, %edi⸩

/-- `infer_body__lmk:` (4 instructions). -/
def b22 : Program := ⸨prog|
infer_body__lmk:
  movl %ebx, %esi
  callq st_mk_pi
  movl %eax, %ebx
  jmp infer_body__lout⸩

def b22w : Program := ⸨prog|
infer_body__lwant:
  cmpw $0, 2(%r15,%rdi,4)
  jne infer_body__lclose
  cmpw $0, 2(%r15,%rax,4)
  jne infer_body__lclose
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  xorl %edx, %edx⸩

/-- `infer_body__lwl:` (20 instructions): the walk over `P`'s arrows, then the body's type against the arrow's. -/
def b22l : Program := ⸨prog|
infer_body__lwl:
  cmpb $7, 0(%r15,%rdi,4)
  jne infer_body__lclose
  movl 4(%r15,%rdi,4), %r8d
  cmpl %r8d, (%rcx,%rdx,4)
  jne infer_body__lclose
  movl 8(%r15,%rdi,4), %edi
  addq $1, %rdx
  cmpq %r13, %rdx
  jb infer_body__lwl
  movq %rax, -24(%rbp)
  movq %rdi, -16(%rbp)
  cmpb $240, 1(%r15,%rdi,4)
  jae infer_body__lwbuild
  leaq (%rbp,%r13,4), %r10
  movq %r13, %r11
  movl %eax, %esi
  xorl %edx, %edx
  callq dom_match_go0
  testl %eax, %eax
  je infer_body__lwbuild⸩

/-- `infer_body__lwsame:` (2 instructions): the lambda's type is `P`. -/
def b22s : Program := ⸨prog|
infer_body__lwsame:
  movq -8(%rbp), %rbx
  jmp infer_body__bdone⸩

/-- `infer_body__lwyes:` (4 instructions): the lambda's type is accepted as `P` (bit 32 of the answer). -/
def b22y : Program := ⸨prog|
infer_body__lwyes:
  movl $1, %ebx
  shlq $32, %rbx
  orq -8(%rbp), %rbx
  jmp infer_body__bdone⸩

/-- `infer_body__lwbuild:` (15 instructions): the arrow's body under the variables is built and compared. -/
def b22b : Program := ⸨prog|
infer_body__lwbuild:
  movq -16(%rbp), %rdi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movl %eax, %esi
  movq -24(%rbp), %rdi
  cmpl %esi, %edi
  je infer_body__lwsame
  leaq (%r12,%r13), %rdx
  callq defeq
  testl %eax, %eax
  jne infer_body__lwyes
  movq -24(%rbp), %rax
  jmp infer_body__lclose⸩

/-- `infer_body__pileaf:` (7 instructions). -/
def b23 : Program := ⸨prog|
infer_body__pileaf:
  movl %eax, %edi
  leaq (%r12,%r13), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %ebx⸩

/-- `infer_body__pout:` (9 instructions). -/
def b24 : Program := ⸨prog|
infer_body__pout:
  subq $1, %r13
  jb infer_body__psort
  movq -40(%rbp), %rcx
  leaq (%rbp,%rcx,4), %rcx
  movl (%rcx,%r13,4), %edi
  movl %ebx, %esi
  callq st_mk_limax
  movl %eax, %ebx
  jmp infer_body__pout⸩

/-- `infer_body__psort:` (3 instructions). -/
def b25 : Program := ⸨prog|
infer_body__psort:
  movl %ebx, %edi
  callq st_mk_sort
  movl %eax, %ebx⸩

/-- `infer_body__bdone:` (4 instructions). -/
def b26 : Program := ⸨prog|
infer_body__bdone:
  movq %rbx, %rax
  movq -48(%rbp), %rcx
  addq %rcx, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__app:` (2 instructions). -/
def b27 : Program := ⸨prog|
infer_body__app:
  movq %rsp, %r9
  movl %ebx, %edi⸩

/-- `infer_body__sp:` (25 instructions). -/
def b27s : Program := ⸨prog|
infer_body__sp:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $16, %rsp
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 12(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp1
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 8(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp2
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 4(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne infer_body__sp3
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 0(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  je infer_body__sp
  movq %rsp, %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp3:` (2 instructions). -/
def b27t3 : Program := ⸨prog|
infer_body__sp3:
  leaq 4(%rsp), %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp2:` (2 instructions). -/
def b27t2 : Program := ⸨prog|
infer_body__sp2:
  leaq 8(%rsp), %rsi
  jmp infer_body__spd⸩

/-- `infer_body__sp1:` (1 instruction). -/
def b27t1 : Program := ⸨prog|
infer_body__sp1:
  leaq 12(%rsp), %rsi⸩

/-- `infer_body__spd:` (22 instructions). -/
def b27k : Program := ⸨prog|
infer_body__spd:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq $48, %rsp
  movq %r9, 0(%rsp)
  subq %rsi, %r9
  shrq $2, %r9
  movq %r9, 8(%rsp)
  movq %rsi, %rbp
  movzwl 2(%r15,%rbx,4), %eax
  movq %rax, 32(%rsp)
  movl %r13d, %esi
  movq %r12, %rdx
  cmpb $4, 0(%r15,%rdi,4)
  jne infer_body__hcall
  movzbl 1240(%r14), %eax
  orl %esi, %eax
  jne infer_body__hcall
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne infer_body__hgot
  cmpl $0, 24(%r15,%rdi,4)
  je infer_body__raw⸩

/-- `infer_body__hcall:` (1 instruction). -/
def b27h : Program := ⸨prog|
infer_body__hcall:
  callq infer⸩

/-- `infer_body__hgot:` (8 instructions). -/
def b27g : Program := ⸨prog|
infer_body__hgot:
  testl %r13d, %r13d
  jne infer_body__hio
  xorl %r13d, %r13d
  movzbl 1240(%r14), %ecx
  orq 32(%rsp), %rcx
  orw 2(%r15,%rax,4), %cx
  movl %eax, %ebx
  jne infer_body__eloop⸩

/-- `infer_body__sloop:` (2 instructions). -/
def b28 : Program := ⸨prog|
infer_body__sloop:
  cmpq 8(%rsp), %r13
  jae infer_body__send⸩

/-- `infer_body__sstep:` (18 instructions). -/
def b28s : Program := ⸨prog|
infer_body__sstep:
  movl (%rbp,%r13,4), %edi
  cmpb $7, 0(%r15,%rbx,4)
  jne infer_body__swhnf
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  ja infer_body__ni_w2
  movl %edi, %eax
  shrl $6, %eax
  movl -268435456(%r15,%rax,4), %eax
  movl %edi, %ecx
  shrl %ecx
  shrl %cl, %eax
  testb $1, %al
  je infer_body__ni_no
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx⸩

/-- `infer_body__ni_probe:` (6 instructions). -/
def b28p : Program := ⸨prog|
infer_body__ni_probe:
  movq (%rcx,%rax), %r8
  cmpl %edi, %r8d
  jne infer_body__ni_next
  movq %r8, %rax
  shrq $32, %rax
  je infer_body__ni_miss⸩

/-- `infer_body__ni_got:` (16 instructions). -/
def b28g : Program := ⸨prog|
infer_body__ni_got:
  movl 4(%r15,%rbx,4), %edi
  cmpw $0, 2(%r15,%rdi,4)
  je infer_body__scmp
  cmpb $1, 0(%r15,%rdi,4)
  je infer_body__sbvar
  cmpb $240, 1(%r15,%rdi,4)
  jae infer_body__smiss
  leaq (%rbp,%r13,4), %r10
  movq %r13, %r11
  movl %eax, %esi
  movq %rax, 24(%rsp)
  xorl %edx, %edx
  callq dom_match_go0
  testl %eax, %eax
  jne infer_body__snext
  jmp infer_body__ni_sm⸩

/-- `infer_body__sbvar:` (3 instructions). -/
def b28a : Program := ⸨prog|
infer_body__sbvar:
  movq %r13, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movl -4(%rbp,%rcx,4), %edi⸩

/-- `infer_body__scmp:` (2 instructions). -/
def b28b : Program := ⸨prog|
infer_body__scmp:
  cmpl %eax, %edi
  je infer_body__snext⸩

/-- `infer_body__smiss:` (1 instructions). -/
def b28c : Program := ⸨prog|
infer_body__smiss:
  movq %rax, 24(%rsp)⸩

/-- `infer_body__ni_sm:` (12 instructions). -/
def b28m : Program := ⸨prog|
infer_body__ni_sm:
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, %rsi
  movq 24(%rsp), %rdi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject⸩

/-- `infer_body__snext:` (4 instructions). -/
def b28d : Program := ⸨prog|
infer_body__snext:
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  cmpq 8(%rsp), %r13
  jb infer_body__sstep⸩

/-- `infer_body__send:` (7 instructions). -/
def b32 : Program := ⸨prog|
infer_body__send:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq 0(%rsp), %rsp
  jmp infer_body__ret⸩

/-- `infer_body__ni_no:` (5 instructions). -/
def b32x : Program := ⸨prog|
infer_body__ni_no:
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx
  prefetcht0 (%rcx,%rax)
  jmp infer_body__ni_miss⸩

/-- `infer_body__ni_next:` (7 instructions). -/
def b32n : Program := ⸨prog|
infer_body__ni_next:
  testq %r8, %r8
  je infer_body__ni_miss
  addq $8, %rax
  testb $127, %al
  jne infer_body__ni_probe
  callq kr_far_t1m
  jmp infer_body__ni_probe⸩

/-- `infer_body__ni_w2:` (3 instructions). -/
def b32w : Program := ⸨prog|
infer_body__ni_w2:
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne infer_body__ni_got⸩

/-- `infer_body__ni_miss:` (5 instructions). -/
def b32m : Program := ⸨prog|
infer_body__ni_miss:
  subq $1, 64(%r14)
  jbe cl_exhausted
  movq %r12, %rdx
  cmpb $6, 0(%r15,%rdi,4)
  je infer_body__ni_lam⸩

/-- `infer_body__ni_call:` (2 instructions). -/
def b32c : Program := ⸨prog|
infer_body__ni_call:
  callq infer_nio_m
  jmp infer_body__ni_got⸩

/-- `infer_body__ni_lam:` (27 instructions): an argument that is a lambda against its domain, an arrow; a domain that it was accepted at before is accepted. -/
def b32l : Program := ⸨prog|
infer_body__ni_lam:
  movl 4(%r15,%rbx,4), %ecx
  cmpb $7, 0(%r15,%rcx,4)
  jne infer_body__ni_call
  movl %ecx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c
  movq %rax, 16(%rsp)
  movl (%rbp,%r13,4), %edi
  movl $4, %esi
  callq kr_x_get
  cmpl 16(%rsp), %eax
  je infer_body__snext
  movq 16(%rsp), %rsi
  shlq $32, %rsi
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_body
  cmpl 16(%rsp), %eax
  jne infer_body__ni_lno
  movq %rax, %rsi
  shrq $32, %rax
  jne infer_body__ni_lwant
  movl (%rbp,%r13,4), %edi
  callq kr_type_put
  jmp infer_body__snext⸩

/-- `infer_body__ni_lwant:` (7 instructions): the wanted type was only accepted: it is kept, where its names are installed. -/
def b32y : Program := ⸨prog|
infer_body__ni_lwant:
  movl 16(%rsp), %edx
  testl $1024, 0(%r15,%rdx,4)
  jne infer_body__snext
  movl (%rbp,%r13,4), %edi
  movl $4, %esi
  callq kr_x_put
  jmp infer_body__snext⸩

/-- `infer_body__ni_lno:` (12 instructions): the lambda's type is not the domain's handle: it is put and compared. -/
def b32o : Program := ⸨prog|
infer_body__ni_lno:
  movq %rax, 24(%rsp)
  movl (%rbp,%r13,4), %edi
  movl %eax, %esi
  callq kr_type_put
  movq 24(%rsp), %rdi
  movq 16(%rsp), %rsi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  jmp infer_body__snext⸩

/-- `infer_body__hio:` (3 instructions). -/
def b27i : Program := ⸨prog|
infer_body__hio:
  movl %eax, %ebx
  xorl %r13d, %r13d
  jmp infer_body__sio⸩

/-- `infer_body__eloop:` (23 instructions). -/
def e1 : Program := ⸨prog|
infer_body__eloop:
  cmpq 8(%rsp), %r13
  jae infer_body__esend
  cmpb $7, 0(%r15,%rbx,4)
  jne infer_body__ewhnf
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_nio
  movq %rax, 24(%rsp)
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq %rax, %rsi
  movq 24(%rsp), %rdi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__eloop⸩

/-- `infer_body__esend:` (7 instructions). -/
def e2 : Program := ⸨prog|
infer_body__esend:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movq 0(%rsp), %rsp
  jmp infer_body__ret⸩

/-- `infer_body__ewhnf:` (15 instructions). -/
def e3 : Program := ⸨prog|
infer_body__ewhnf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  cmpb $7, 0(%r15,%rax,4)
  jne cl_reject
  movl %eax, %ebx
  leaq (%rbp,%r13,4), %rbp
  subq %r13, 8(%rsp)
  xorl %r13d, %r13d
  jmp infer_body__eloop⸩

/-- `infer_body__swhnf:` (5 instructions). -/
def b29 : Program := ⸨prog|
infer_body__swhnf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_c⸩

/-- `infer_body__swhnf_t:` (25 instructions). -/
def b29t : Program := ⸨prog|
infer_body__swhnf_t:
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl %eax, %ebx
  leaq (%rbp,%r13,4), %rbp
  subq %r13, 8(%rsp)
  xorl %r13d, %r13d
  cmpw $0, 2(%r15,%rbx,4)
  jne infer_body__eloop
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_nio
  movl %eax, %edi
  movl 4(%r15,%rbx,4), %esi
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__sloop⸩

/-- `infer_body__raw:` (32 instructions). -/
def r0 : Program := ⸨prog|
infer_body__raw:
  movl 0(%r15,%rdi,4), %eax
  testl $1024, %eax
  jne infer_body__hcall
  cmpq $0, 536(%r14)
  jne infer_body__hcall
  cmpw $0, 2(%r15,%rbx,4)
  jne infer_body__hcall
  cmpq $65534, 8(%rsp)
  ja infer_body__hcall
  movl 12(%r15,%rdi,4), %r8d
  movq 8(%r15,%r8,4), %r9
  testq %r9, %r9
  je infer_body__hcall
  movl 8(%r15,%rdi,4), %ecx
  movl 16(%r15,%rcx,4), %ecx
  testl %ecx, %ecx
  je infer_body__hcall
  movq 1248(%r14), %r10
  leaq (%r10,%rcx,8), %r11
  movl 12(%r11), %ecx
  leaq (%r10,%rcx,8), %r10
  movl (%r10), %ecx
  cmpq %r9, %rcx
  jne infer_body__hcall
  movl 16(%r11), %ebx
  testl $512, 0(%r15,%rbx,4)
  je infer_body__hcall
  cmpw $0, 2(%r15,%rbx,4)
  jne infer_body__hcall
  addq $4, %r10
  leaq 16(%r15,%r8,4), %r11
  xorl %ecx, %ecx⸩

/-- `infer_body__ridl:` (10 instructions). -/
def r1 : Program := ⸨prog|
infer_body__ridl:
  movl (%r11,%rcx,4), %eax
  cmpb $20, 0(%r15,%rax,4)
  jne infer_body__rmark
  movl 8(%r15,%rax,4), %eax
  cmpl (%r10,%rcx,4), %eax
  jne infer_body__rmark
  addq $1, %rcx
  cmpq %r9, %rcx
  jb infer_body__ridl
  jmp infer_body__hcall⸩

/-- `infer_body__rmark:` (3 instructions). -/
def r2 : Program := ⸨prog|
infer_body__rmark:
  movq %rdi, 32(%rsp)
  movl $1, 24(%r15,%rdi,4)
  xorl %r13d, %r13d⸩

/-- `infer_body__rloop:` (8 instructions). -/
def r3 : Program := ⸨prog|
infer_body__rloop:
  cmpq 8(%rsp), %r13
  jae infer_body__rend
  movl (%rbp,%r13,4), %edi
  cmpb $7, 0(%r15,%rbx,4)
  jne infer_body__rwhnf
  movq %r12, %rdx
  cmpb $6, 0(%r15,%rdi,4)
  je infer_body__rlam⸩

/-- `infer_body__rnio:` (1 instruction). -/
def r4 : Program := ⸨prog|
infer_body__rnio:
  callq infer_nio⸩

/-- `infer_body__rgot:` (11 instructions). -/
def r5 : Program := ⸨prog|
infer_body__rgot:
  movq %rax, 24(%rsp)
  movl 4(%r15,%rbx,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je infer_body__rbvar
  testl $512, 0(%r15,%rdi,4)
  jne infer_body__rlv
  cmpw $0, 2(%r15,%rdi,4)
  jne infer_body__rlv
  cmpl %eax, %edi
  je infer_body__rnext
  jmp infer_body__rsm⸩

/-- `infer_body__rlv:` (21 instructions). -/
def r6 : Program := ⸨prog|
infer_body__rlv:
  cmpb $240, 1(%r15,%rdi,4)
  jae infer_body__rsm
  movl %eax, %esi
  xorl %edx, %edx
  movq %r13, %r11
  leaq (%rbp,%r13,4), %r10
  pushq %rbx
  pushq %r12
  movq 48(%rsp), %rcx
  movl 8(%r15,%rcx,4), %r8d
  movl 16(%r15,%r8,4), %r8d
  movq 1248(%r14), %r9
  movl 12(%r9,%r8,8), %r8d
  leaq 4(%r9,%r8,8), %rbx
  movl 12(%r15,%rcx,4), %ecx
  leaq 16(%r15,%rcx,4), %r12
  callq dom_match_lv
  popq %r12
  popq %rbx
  testl %eax, %eax
  jne infer_body__rnext⸩

/-- `infer_body__rsm:` (7 instructions). -/
def r7 : Program := ⸨prog|
infer_body__rsm:
  movl 4(%r15,%rbx,4), %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  movq 32(%rsp), %rcx
  callq inst_lr
  movq %rax, %rsi
  movq 24(%rsp), %rdi⸩

/-- `infer_body__rask:` (5 instructions). -/
def r8 : Program := ⸨prog|
infer_body__rask:
  movq %r12, %rdx
  movl (%rbp,%r13,4), %ecx
  callq infer_darg
  testl %eax, %eax
  je cl_reject⸩

/-- `infer_body__rnext:` (3 instructions). -/
def r9 : Program := ⸨prog|
infer_body__rnext:
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__rloop⸩

/-- `infer_body__rbvar:` (9 instructions). -/
def r10 : Program := ⸨prog|
infer_body__rbvar:
  movq 8(%r15,%rdi,4), %rcx
  movq %r13, %r11
  cmpq %r11, %rcx
  jae infer_body__rsm
  leaq (%rbp,%r13,4), %r10
  negq %rcx
  cmpl %eax, -4(%r10,%rcx,4)
  je infer_body__rnext
  jmp infer_body__rsm⸩

/-- `infer_body__rend:` (7 instructions). -/
def r11 : Program := ⸨prog|
infer_body__rend:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  movq 32(%rsp), %rcx
  callq inst_lr
  movq 0(%rsp), %rsp
  jmp infer_body__ret⸩

/-- `infer_body__rwhnf:` (6 instructions). -/
def r12 : Program := ⸨prog|
infer_body__rwhnf:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  movq 32(%rsp), %rcx
  callq inst_lr
  jmp infer_body__swhnf_t⸩

/-- `infer_body__rlam:` (34 instructions). -/
def r13 : Program := ⸨prog|
infer_body__rlam:
  subq $1, 64(%r14)
  jb cl_exhausted
  callq kr_type_get
  testl %eax, %eax
  jne infer_body__rgot
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  movl 4(%r15,%rbx,4), %ecx
  cmpb $7, 0(%r15,%rcx,4)
  jne infer_body__rnio
  movl %ecx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  movq 32(%rsp), %rcx
  callq inst_lr
  movq %rax, 16(%rsp)
  movl (%rbp,%r13,4), %edi
  movl $4, %esi
  callq kr_x_get
  cmpl 16(%rsp), %eax
  je infer_body__rnext
  movq 16(%rsp), %rsi
  shlq $32, %rsi
  movl (%rbp,%r13,4), %edi
  movq %r12, %rdx
  callq infer_body
  cmpl 16(%rsp), %eax
  jne infer_body__rlno
  movq %rax, %rsi
  shrq $32, %rax
  jne infer_body__rlwant
  movl (%rbp,%r13,4), %edi
  callq kr_type_put
  jmp infer_body__rnext⸩

/-- `infer_body__rlwant:` (7 instructions): the wanted type was only accepted: it is kept, where its names are installed. -/
def r13w : Program := ⸨prog|
infer_body__rlwant:
  movl 16(%rsp), %edx
  testl $1024, 0(%r15,%rdx,4)
  jne infer_body__rnext
  movl (%rbp,%r13,4), %edi
  movl $4, %esi
  callq kr_x_put
  jmp infer_body__rnext⸩

/-- `infer_body__rlno:` (7 instructions). -/
def r14 : Program := ⸨prog|
infer_body__rlno:
  movq %rax, 24(%rsp)
  movl (%rbp,%r13,4), %edi
  movl %eax, %esi
  callq kr_type_put
  movq 24(%rsp), %rdi
  movq 16(%rsp), %rsi
  jmp infer_body__rask⸩

/-- `infer_body__sio:` (8 instructions). -/
def b30 : Program := ⸨prog|
infer_body__sio:
  cmpq 8(%rsp), %r13
  jae infer_body__esend
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne infer_body__siow
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %r13
  jmp infer_body__sio⸩

/-- `infer_body__siow:` (16 instructions). -/
def b31 : Program := ⸨prog|
infer_body__siow:
  movl %ebx, %edi
  leaq (%rbp,%r13,4), %rsi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %ebx
  leaq (%rbp,%r13,4), %rbp
  subq %r13, 8(%rsp)
  movl $1, %r13d
  jmp infer_body__sio⸩

/-- `infer_body__lets_ty_open:` (2 instructions). -/
def n_lets_ty_open : Program := ⸨prog|
infer_body__lets_ty_open:
  callq inst_rev_range_m
  jmp infer_body__lets_ty_put⸩

/-- `infer_body__lets_val_open:` (2 instructions). -/
def n_lets_val_open : Program := ⸨prog|
infer_body__lets_val_open:
  callq inst_rev_range_m
  jmp infer_body__lets_val_put⸩

/-- `infer_body__lets_end_open:` (2 instructions). -/
def n_lets_end_open : Program := ⸨prog|
infer_body__lets_end_open:
  callq inst_rev_range_m
  jmp infer_body__lets_end_put⸩

/-- `infer_body__proj:` (56 instructions). -/
def b33 : Program := ⸨prog|
infer_body__proj:
  movl 12(%r15,%rbx,4), %edi
  movl %r13d, %esi
  movq %r12, %rdx
  callq infer
  movl %eax, %edi
  movq %r12, %rsi
  callq whnf
  movl %eax, %ebp
  movl %eax, %edi
  callq spine_len
  movq %rax, 0(%rsp)
  movzbl 0(%r15,%rdx,4), %ecx
  cmpl $4, %ecx
  jne cl_reject
  movl 12(%r15,%rdx,4), %ecx
  movq %rcx, 8(%rsp)
  movl 8(%r15,%rdx,4), %edi
  movq %rdi, 16(%rsp)
  movq 24(%r15,%rbx,4), %rsi
  callq env_find_proj
  testq %rax, %rax
  je infer_body__pmiss
  movq %rax, 24(%rsp)
  movq %rdx, 32(%rsp)
  movq 16(%rsp), %rcx
  cmpl 8(%r15,%rbx,4), %ecx
  jne cl_reject
  movl 8(%rax), %ecx
  cmpq 0(%rsp), %rcx
  jne cl_reject
  movq 1248(%r14), %rcx
  movl 12(%rdx), %eax
  movl (%rcx,%rax,8), %eax
  movq 8(%rsp), %rcx
  cmpq 8(%r15,%rcx,4), %rax
  jne cl_decline
  movq 24(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq 32(%rsp), %rdx
  movq 24(%r15,%rbx,4), %rcx
  movq %r12, %r8
  callq infer_guard
  movq 32(%rsp), %rdx
  movq 1248(%r14), %rdi
  movl 12(%rdx), %eax
  leaq (%rdi,%rax,8), %rdi
  movl (%rdi), %edx
  addq $4, %rdi
  movq 8(%rsp), %rax
  leaq 16(%r15,%rax,4), %rsi
  movq 24(%rsp), %rax
  movq 24(%r15,%rbx,4), %rcx
  movl 16(%rax,%rcx,4), %ecx
  callq inst_lparams
  movl %eax, %r13d
  movq 0(%rsp), %r9⸩

/-- `infer_body__ptype:` (23 instructions). -/
def b34 : Program := ⸨prog|
infer_body__ptype:
  leaq 19(,%r9,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rcx, %r12
  movl %ebp, %edi
  movq %r9, %rbp
  movq %rsp, %rsi
  movq %r9, %rdx
  callq spine_fill
  movl 12(%r15,%rbx,4), %eax
  movl %eax, (%rsp,%rbp,4)
  movl %r13d, %edi
  leaq 4(%rsp,%rbp,4), %rsi
  leaq 1(%rbp), %rdx
  xorl %ecx, %ecx
  callq inst_rev_range_m
  addq %r12, %rsp
  jmp infer_body__ret⸩

/-- `infer_body__pmiss:` (29 instructions). -/
def b35 : Program := ⸨prog|
infer_body__pmiss:
  movq 16(%rsp), %rdi
  callq env_find_table
  testq %rax, %rax
  jne cl_reject
  movq 16(%rsp), %rdi
  cmpl 8(%r15,%rbx,4), %edi
  jne cl_reject
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $4, 0(%rax)
  jne cl_reject
  movl 36(%rax), %ecx
  leaq (%rdx,%rcx,8), %rcx
  cmpl $1, (%rcx)
  jne cl_reject
  movl 24(%rax), %r8d
  cmpq 0(%rsp), %r8
  jae cl_reject
  movl 4(%rcx), %edi
  callq env_find
  testq %rax, %rax
  je cl_reject
  cmpb $5, 0(%rax)
  jne cl_reject
  movl 28(%rax), %ecx
  cmpq %rcx, 24(%r15,%rbx,4)
  jb cl_decline
  jmp cl_reject⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b3a ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b10n ++ b10c ++ b10d ++ b10l ++ n_lets_ty_put ++
  n_lets_val_put ++ b10f ++ n_lets_end_put ++ b11 ++ b12 ++ b12f ++ b12n ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b19c ++ b20 ++ b21 ++
  b22 ++ b22w ++ b22l ++ b22s ++ b22y ++ b22b ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b27s ++ b27t3 ++ b27t2 ++ b27t1 ++ b27k ++ b27h ++ b27g ++ b28 ++
  b28s ++ b28p ++ b28g ++ b28a ++ b28b ++ b28c ++ b28m ++ b28d ++ b32 ++ b32x ++ b32n ++ b32w ++ b32m ++ b32c ++ b32l ++ b32y ++ b32o ++ b27i ++
  e1 ++ e2 ++ e3 ++ b29 ++ b29t ++ r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r13w ++ r14 ++ b30 ++
  b31 ++ n_lets_ty_open ++ n_lets_val_open ++ n_lets_end_open ++ b33 ++ b34 ++ b35

end ConLecheX86.F2.Prove.F7.InferBody

namespace ConLecheX86.F2.Prove.F7.InferDarg
open_if_ns ConLecheX86.Prove.F7.InferDarg ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_darg:` (12 instructions). -/
def b0 : Program := ⸨prog|
infer_darg:
  cmpb $5, 0(%r15,%rcx,4)
  jne defeq
  movl 4(%r15,%rcx,4), %ecx
  cmpb $5, 0(%r15,%rcx,4)
  jne defeq
  movl 4(%r15,%rcx,4), %ecx
  cmpb $4, 0(%r15,%rcx,4)
  jne defeq
  movl 8(%r15,%rcx,4), %ecx
  cmpl 8372(%r14), %ecx
  jne defeq
  jmp defeq_e⸩

def code : Program := b0

end ConLecheX86.F2.Prove.F7.InferDarg

namespace ConLecheX86.F2.Prove.F7.InferGuard
open_if_ns ConLecheX86.Prove.F7.InferGuard ConLecheX86.Prove.F7 ConLecheX86.Prove

/-- `infer_guard:` (13 instructions). -/
def b0 : Program := ⸨prog|
infer_guard:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $56, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movq %r8, 40(%rsp)
  movl 16(%rdx), %eax⸩

/-- `infer_guard__gres:` (5 instructions). -/
def b1 : Program := ⸨prog|
infer_guard__gres:
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $7, %ecx
  jne infer_guard__gresend
  movl 8(%r15,%rax,4), %eax
  jmp infer_guard__gres⸩

/-- `infer_guard__gresend:` (9 instructions). -/
def b2 : Program := ⸨prog|
infer_guard__gresend:
  cmpl $3, %ecx
  jne infer_guard__gformer
  movl 8(%r15,%rax,4), %edi
  callq lvl_zeroness
  cmpl $1, %eax
  jne infer_guard__gok
  movl 8456(%r14), %eax
  movq %rax, 32(%rsp)
  jmp infer_guard__grows⸩

/-- `infer_guard__gformer:` (28 instructions). -/
def b3 : Program := ⸨prog|
infer_guard__gformer:
  movq 16(%rsp), %rdx
  movq 1248(%r14), %rdi
  movl 12(%rdx), %eax
  leaq (%rdi,%rax,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movq 8(%rsp), %r9
  leaq 16(%r15,%r9,4), %rsi
  movq 8(%r15,%r9,4), %rax
  cmpq %r8, %rax
  cmovaq %r8, %rax
  movl 16(%rdx), %ecx
  movq %rax, %rdx
  callq inst_lparams
  movq 16(%rsp), %rdx
  movl 24(%rdx), %esi
  movl 28(%rdx), %ecx
  addq %rcx, %rsi
  movl %eax, %edi
  movq 40(%rsp), %rdx
  callq former_sort_loop
  testl %eax, %eax
  je cl_reject
  movq %rax, 32(%rsp)
  movl %eax, %edi
  callq lvl_zeroness
  testl %eax, %eax
  je infer_guard__gok⸩

/-- `infer_guard__grows:` (45 instructions). -/
def b4 : Program := ⸨prog|
infer_guard__grows:
  movq 0(%rsp), %rax
  movl 0(%rax), %edi
  callq env_find
  testq %rax, %rax
  je cl_reject
  movl 12(%rax), %ecx
  leaq (%rdx,%rcx,8), %rdi
  movl (%rdi), %r8d
  addq $4, %rdi
  movl 16(%rax), %ecx
  movq 8(%rsp), %r9
  leaq 16(%r15,%r9,4), %rsi
  movq 8(%r15,%r9,4), %rdx
  cmpq %r8, %rdx
  cmovaq %r8, %rdx
  callq inst_lparams
  movl %eax, %ebx
  movq 0(%rsp), %rdx
  movl 8(%rdx), %r9d
  movq 24(%rsp), %r8
  leaq 15(,%r9,4), %rcx
  andq $-16, %rcx
  movq %r8, %rdx
  shlq $4, %rdx
  addq %rdx, %rcx
  addq $80, %rcx
  movq 32(%rsp), %r10
  movq 40(%rsp), %r11
  cmpq $536870912, %r11
  jae cl_exhausted
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted
  cmpq %rcx, %rax
  jb cl_exhausted
  subq %rcx, %rsp
  movq %rsp, %rbp
  movq %rcx, 0(%rbp)
  movq $0, 8(%rbp)
  movq $0, 16(%rbp)
  movq %r8, 24(%rbp)
  movq %r9, 32(%rbp)
  movq %r10, 40(%rbp)
  movq %r11, 48(%rbp)
  leaq 80(%rbp,%rdx), %r13⸩

/-- `infer_guard__gopen:` (22 instructions). -/
def b5 : Program := ⸨prog|
infer_guard__gopen:
  movq 8(%rbp), %rax
  cmpq 32(%rbp), %rax
  jae infer_guard__gopened
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movl 4(%r15,%rbx,4), %edi
  leaq (%r13,%rax,4), %rsi
  movq %rax, %rdx
  xorl %ecx, %ecx
  callq inst_list
  movq 8(%rbp), %rdi
  addq 48(%rbp), %rdi
  movl %eax, %esi
  xorl %edx, %edx
  callq ctx_open
  movq 8(%rbp), %rcx
  movl %eax, (%r13,%rcx,4)
  movl 8(%r15,%rbx,4), %ebx
  addq $1, %rcx
  movq %rcx, 8(%rbp)
  jmp infer_guard__gopen⸩

/-- `infer_guard__gopened:` (2 instructions). -/
def b6 : Program := ⸨prog|
infer_guard__gopened:
  movq %rbx, 56(%rbp)
  movq $0, 8(%rbp)⸩

/-- `infer_guard__gfast:` (15 instructions). -/
def b7 : Program := ⸨prog|
infer_guard__gfast:
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne infer_guard__gslow
  movq 8(%rbp), %rax
  cmpq 24(%rbp), %rax
  je infer_guard__gfastlast
  xorl %edi, %edi
  movq %rax, %rsi
  movl 4(%r15,%rbx,4), %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne infer_guard__gslow
  movl 8(%r15,%rbx,4), %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__gfast⸩

/-- `infer_guard__gfastlast:` (14 instructions). -/
def b8 : Program := ⸨prog|
infer_guard__gfastlast:
  xorl %edi, %edi
  movq %rax, %rsi
  movl %ebx, %edx
  callq has_loose_bvar_in
  testl %eax, %eax
  jne infer_guard__gslow
  movl 4(%r15,%rbx,4), %edi
  movq 32(%rbp), %rdx
  leaq (%r13,%rdx,4), %rsi
  movq 24(%rbp), %rcx
  callq inst_list
  movl %eax, 72(%rbp)
  movq $1, 16(%rbp)
  jmp infer_guard__gcheck⸩

/-- `infer_guard__gslow:` (7 instructions). -/
def b9 : Program := ⸨prog|
infer_guard__gslow:
  movq 56(%rbp), %rdi
  movq 32(%rbp), %rdx
  leaq (%r13,%rdx,4), %rsi
  xorl %ecx, %ecx
  callq inst_list
  movl %eax, %ebx
  movq $0, 8(%rbp)⸩

/-- `infer_guard__ggo:` (29 instructions). -/
def b10 : Program := ⸨prog|
infer_guard__ggo:
  movzbl 0(%r15,%rbx,4), %ecx
  cmpl $7, %ecx
  jne cl_reject
  movq 8(%rbp), %rax
  cmpq 24(%rbp), %rax
  je infer_guard__glast
  xorl %edi, %edi
  movl 8(%r15,%rbx,4), %esi
  callq has_loose_bvar
  testl %eax, %eax
  je infer_guard__gskip
  movq 16(%rbp), %rcx
  shlq $4, %rcx
  movl 4(%r15,%rbx,4), %edx
  movl %edx, 72(%rbp,%rcx)
  addq $1, 16(%rbp)
  movq 8(%rbp), %rdi
  addq 32(%rbp), %rdi
  addq 48(%rbp), %rdi
  movl %edx, %esi
  xorl %edx, %edx
  callq ctx_open
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__ggo⸩

/-- `infer_guard__gskip:` (3 instructions). -/
def b11 : Program := ⸨prog|
infer_guard__gskip:
  movl 8(%r15,%rbx,4), %ebx
  addq $1, 8(%rbp)
  jmp infer_guard__ggo⸩

/-- `infer_guard__glast:` (5 instructions). -/
def b12 : Program := ⸨prog|
infer_guard__glast:
  movq 16(%rbp), %rcx
  shlq $4, %rcx
  movl 4(%r15,%rbx,4), %edx
  movl %edx, 72(%rbp,%rcx)
  addq $1, 16(%rbp)⸩

/-- `infer_guard__gcheck:` (4 instructions). -/
def b13 : Program := ⸨prog|
infer_guard__gcheck:
  movq 32(%rbp), %rax
  addq 24(%rbp), %rax
  addq %rax, 48(%rbp)
  movq $0, 8(%rbp)⸩

/-- `infer_guard__gcloop:` (23 instructions). -/
def b14 : Program := ⸨prog|
infer_guard__gcloop:
  movq 8(%rbp), %rax
  cmpq 16(%rbp), %rax
  jae infer_guard__gfree
  shlq $4, %rax
  movl 72(%rbp,%rax), %edi
  movl $1, %esi
  movq 48(%rbp), %rdx
  callq infer
  movq 8(%rbp), %rcx
  shlq $4, %rcx
  movl %eax, %edi
  movq 48(%rbp), %rsi
  callq whnf
  movzbl 0(%r15,%rax,4), %ecx
  cmpl $3, %ecx
  jne cl_reject
  movl 8(%r15,%rax,4), %esi
  movl 40(%rbp), %edi
  callq lvl_zero_where_zero
  testl %eax, %eax
  je cl_reject
  addq $1, 8(%rbp)
  jmp infer_guard__gcloop⸩

/-- `infer_guard__gfree:` (2 instructions). -/
def b15 : Program := ⸨prog|
infer_guard__gfree:
  movq 0(%rbp), %rcx
  addq %rcx, %rsp⸩

/-- `infer_guard__gok:` (6 instructions). -/
def b16 : Program := ⸨prog|
infer_guard__gok:
  addq $56, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16

end ConLecheX86.F2.Prove.F7.InferGuard
