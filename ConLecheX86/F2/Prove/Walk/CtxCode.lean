import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Ctx.PlaceCode
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.CtxCode

set_option maxRecDepth 8192

/-- `ctx_open:` (5 instructions). -/
def o0 : Program := ⸨prog|
ctx_open:
  cmpq $65536, %rdi
  jae ctx_open__far
  movq 3672(%r14), %rax
  cmpq %rdi, %rax
  jne ctx_open__adj⸩

/-- `ctx_open__top:` (15 instructions). -/
def oTop : Program := ⸨prog|
ctx_open__top:
  leaq 1(%rdi), %rax
  movq %rax, 3672(%r14)
  pushq %rsi
  pushq %rdx
  pushq %rdi
  movq %rsi, %r8
  shlq $32, %r8
  orq $1073741824, %r8
  movl %esi, %ecx
  andl $2046, %ecx
  movl 2637824(%r14,%rcx,2), %eax
  cmpq %r8, 8(%r15,%rax,4)
  jne ctx_open__fv
  cmpb $2, (%r15,%rax,4)
  je ctx_open__fvd⸩

def oFv : Program := ⸨prog|
ctx_open__fv:
  movl $1073741824, %edi
  callq st_mk_fvar_n
  movq 16(%rsp), %rcx
  andl $2046, %ecx
  movl %eax, 2637824(%r14,%rcx,2)⸩

def oFvd : Program := ⸨prog|
ctx_open__fvd:
  popq %rdi
  movl 20(%r15,%rax,4), %ecx
  cmpq %rdi, %rcx
  jae ctx_open__first
  movq %rcx, %r8
  shlq $4, %r8
  cmpl %eax, 277872640(%r14,%r8)
  je ctx_open__again⸩

/-- `ctx_open__first:` (6 instructions). -/
def oFirst : Program := ⸨prog|
ctx_open__first:
  popq %rdx
  popq %rsi
  movq %rdi, %r8
  shlq $4, %r8
  movl %edi, 277872644(%r14,%r8)
  movl %edi, 277872648(%r14,%r8)⸩

/-- `ctx_open__put:` (9 instructions). -/
def oPut : Program := ⸨prog|
ctx_open__put:
  movq $0, 54525952(%r14,%rdi,8)
  movl %edi, 20(%r15,%rax,4)
  movl %eax, 277872640(%r14,%r8)
  movl %eax, %r9d
  testq %rdx, %rdx
  je ctx_open__min
  movl 277872636(%r14,%r8), %ecx
  cmpl %r9d, %ecx
  cmovbl %ecx, %r9d⸩

/-- `ctx_open__min:` (2 instructions). -/
def oMin : Program := ⸨prog|
ctx_open__min:
  movl %r9d, 277872652(%r14,%r8)
  retq⸩

/-- `ctx_open__again:` (14 instructions). -/
def oAgain : Program := ⸨prog|
ctx_open__again:
  movl 277872648(%r14,%r8), %r9d
  movl %edi, 277872648(%r14,%r8)
  movq %rdi, %r8
  shlq $4, %r8
  movl %ecx, 277872644(%r14,%r8)
  movl %r9d, 277872648(%r14,%r8)
  shlq $4, %r9
  movl 277872640(%r14,%r9), %eax
  movq 8(%rsp), %rsi
  pushq %rdi
  movl 8(%r15,%rax,4), %edi
  addl $1, %edi
  cmpl $2147483647, %edi
  jae ctx_open__hi⸩

/-- `ctx_open__named:` (7 instructions). -/
def oNamed : Program := ⸨prog|
ctx_open__named:
  callq st_mk_fvar_n
  popq %rdi
  popq %rdx
  popq %rsi
  movq %rdi, %r8
  shlq $4, %r8
  jmp ctx_open__put⸩

/-- `ctx_open__hi:` (11 instructions). -/
def oHi : Program := ⸨prog|
ctx_open__hi:
  movl 0(%rsp), %eax
  movl 3744(%r14), %ecx
  cmpl %eax, %ecx
  jae ctx_open__least
  movq %rcx, %r9
  shlq $4, %r9
  movl 277872640(%r14,%r9), %r9d
  testl %r9d, %r9d
  je ctx_open__least
  cmpl $2147483647, 8(%r15,%r9,4)
  jae ctx_open__named⸩

/-- `ctx_open__least:` (2 instructions). -/
def oLeast : Program := ⸨prog|
ctx_open__least:
  movl %eax, 3744(%r14)
  jmp ctx_open__named⸩

/-- `ctx_open__adj:` (1 instructions). -/
def oAdj : Program := ⸨prog|
ctx_open__adj:
  jb ctx_open__fill⸩

/-- `ctx_open__off:` (9 instructions). -/
def oOff : Program := ⸨prog|
ctx_open__off:
  subq $1, %rax
  movq %rax, %r8
  shlq $4, %r8
  movl 277872644(%r14,%r8), %ecx
  cmpl %eax, %ecx
  je ctx_open__offn
  movl 277872648(%r14,%r8), %r9d
  shlq $4, %rcx
  movl %r9d, 277872648(%r14,%rcx)⸩

/-- `ctx_open__offn:` (3 instructions). -/
def oOffn : Program := ⸨prog|
ctx_open__offn:
  cmpq %rdi, %rax
  jne ctx_open__off
  jmp ctx_open__top⸩

/-- `ctx_open__fill:` (9 instructions). -/
def oFill : Program := ⸨prog|
ctx_open__fill:
  movq %rax, %r8
  shlq $4, %r8
  movl $0, 277872640(%r14,%r8)
  movl %eax, 277872644(%r14,%r8)
  movq $0, 54525952(%r14,%rax,8)
  addq $1, %rax
  cmpq %rdi, %rax
  jne ctx_open__fill
  jmp ctx_open__top⸩

def oFar : Program := ⸨prog|
ctx_open__far:
  jmp st_mk_fvar
  retq⸩

/-- `ctx_close:` (14 instructions). -/
def c0 : Program := ⸨prog|
ctx_close:
  movl %edi, %eax
  testq %rdx, %rdx
  je ctx_close__ret
  testl $256, 0(%r15,%rdi,4)
  je ctx_close__ret
  leaq (%rsi,%rdx), %r8
  cmpq $65536, %r8
  ja ctx_close__far
  shlq $4, %r8
  movl 277872636(%r14,%r8), %r8d
  cmpl %r8d, %edi
  jb ctx_close__ret
  movl 3660(%r14), %ecx
  movl %ecx, 3684(%r14)⸩

/-- `ctx_close__low:` (3 instructions). -/
def cLow : Program := ⸨prog|
ctx_close__low:
  movl %r8d, 3680(%r14)
  addl $65536, 3640(%r14)
  jb ctx_close__wrap⸩

/-- `ctx_close__run:` (7 instructions). -/
def cRun : Program := ⸨prog|
ctx_close__run:
  pushq %r13
  shlq $32, %rdx
  orq %rdx, %rsi
  movq %rsi, %r13
  xorl %esi, %esi
  callq ctx_gn_run
  popq %r13⸩

/-- `ctx_close__ret:` (1 instructions). -/
def cRet : Program := ⸨prog|
ctx_close__ret:
  retq⸩

/-- `ctx_close__far:` (7 instructions). -/
def cFar : Program := ⸨prog|
ctx_close__far:
  movq %rsi, %r8
  orq %rdx, %r8
  shrq $32, %r8
  jne cl_exhausted
  xorl %r8d, %r8d
  movl $-1, 3684(%r14)
  jmp ctx_close__low⸩

def cWrap : Program := ⸨prog|
ctx_close__wrap:
  pushq %rdi
  callq wk_clear
  popq %rdi
  jmp ctx_close__run
  retq
  retq
  retq⸩

/-- `ctx_go:` (18 instructions). -/
def b5 : Program := ⸨prog|
ctx_go:
  movl 0(%r15,%rdi,4), %eax
  cmpb $2, %al
  je ctx_go__fvar
  movq %rsi, %rdx
  shlq $32, %rdx
  orq %rdi, %rdx
  movabsq $11400714819323198485, %rcx
  imulq %rdx, %rcx
  shrq $44, %rcx
  andq $-16, %rcx
  addq 928(%r14), %rcx
  cmpq %rdx, 2097152(%rcx)
  jne ctx_go__miss
  movl 532(%r14), %r9d
  cmpl %r9d, 2097160(%rcx)
  jne ctx_go__miss
  movl 2097164(%rcx), %eax
  retq⸩

/-- `ctx_go__miss:` (2 instructions). -/
def b6 : Program := ⸨prog|
ctx_go__miss:
  subl $1, 3684(%r14)
  jb ctx_go__ask⸩

/-- `ctx_go__walk:` (14 instructions). -/
def bWalk : Program := ⸨prog|
ctx_go__walk:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  cmpb $5, %al
  jne ctx_go__notapp
  pushq %r12
  movl 4(%r15,%rdi,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__app_f
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__app_f
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__app_f:` (11 instructions). -/
def b7 : Program := ⸨prog|
ctx_go__app_f:
  movl %edi, %r12d
  movl 16(%rsp), %eax
  movl 8(%r15,%rax,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__app_a
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__app_a
  movl 20(%rsp), %esi
  callq ctx_go
  movl %eax, %edi
  movl 16(%rsp), %eax⸩

/-- `ctx_go__app_a:` (4 instructions). -/
def b8 : Program := ⸨prog|
ctx_go__app_a:
  cmpl %r12d, 4(%r15,%rax,4)
  jne ctx_go__app_mk
  cmpl %edi, 8(%r15,%rax,4)
  je ctx_go__out⸩

/-- `ctx_go__app_mk:` (3 instructions). -/
def bAppMk : Program := ⸨prog|
ctx_go__app_mk:
  movl %edi, %esi
  movl %r12d, %edi
  callq st_mk_app⸩

/-- `ctx_go__out:` (1 instructions). -/
def b9 : Program := ⸨prog|
ctx_go__out:
  popq %r12⸩

/-- `ctx_go__out2:` (7 instructions). -/
def bOut2 : Program := ⸨prog|
ctx_go__out2:
  popq %rcx
  popq %rdx
  movq %rdx, 2097152(%rcx)
  movl 532(%r14), %r9d
  movl %r9d, 2097160(%rcx)
  movl %eax, 2097164(%rcx)
  retq⸩

/-- `ctx_go__same:` (1 instructions). -/
def bSame : Program := ⸨prog|
ctx_go__same:
  movl %ebx, %eax⸩

/-- `ctx_go__out5:` (4 instructions). -/
def bOut5 : Program := ⸨prog|
ctx_go__out5:
  popq %r12
  popq %rbp
  popq %rbx
  jmp ctx_go__out2⸩

/-- `ctx_go__notapp:` (11 instructions). -/
def b10 : Program := ⸨prog|
ctx_go__notapp:
  cmpb $6, %al
  je ctx_go__bin
  cmpb $7, %al
  je ctx_go__bin
  cmpb $8, %al
  je ctx_go__let
  cmpb $11, %al
  je ctx_go__proj
  addq $16, %rsp
  movl %edi, %eax
  retq⸩

/-- `ctx_go__fvar:` (13 instructions). -/
def b11 : Program := ⸨prog|
ctx_go__fvar:
  movl 20(%r15,%rdi,4), %ecx
  cmpl $65536, %ecx
  jae ctx_go__num
  movq %rcx, %rdx
  shlq $4, %rdx
  cmpl %edi, 277872640(%r14,%rdx)
  jne ctx_go__num
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jae ctx_go__num⸩

/-- `ctx_go__fvb:` (5 instructions). -/
def bFvb : Program := ⸨prog|
ctx_go__fvb:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  subq %rcx, %rdx
  leaq -1(%rsi,%rdx), %rdi
  jmp st_mk_bvar⸩

/-- `ctx_go__num:` (11 instructions). -/
def bNum : Program := ⸨prog|
ctx_go__num:
  movl 8(%r15,%rdi,4), %ecx
  cmpl $536870912, %ecx
  jae ctx_go__keep
  cmpl $65536, %ecx
  jb ctx_go__keep
  movl %r13d, %edx
  subq %rdx, %rcx
  movq %r13, %rdx
  shrq $32, %rdx
  cmpq %rdx, %rcx
  jb ctx_go__fvb⸩

/-- `ctx_go__keep:` (2 instructions). -/
def b12 : Program := ⸨prog|
ctx_go__keep:
  movl %edi, %eax
  retq⸩

/-- `ctx_go__bin:` (13 instructions). -/
def b13 : Program := ⸨prog|
ctx_go__bin:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 4(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__bin_t
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__bin_t
  movq %rbp, %rsi
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__bin_t:` (11 instructions). -/
def b14 : Program := ⸨prog|
ctx_go__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 8(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__bin_b
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__bin_b
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__bin_b:` (4 instructions). -/
def b15 : Program := ⸨prog|
ctx_go__bin_b:
  cmpl %r12d, 4(%r15,%rbx,4)
  jne ctx_go__bin_mk
  cmpl %edi, 8(%r15,%rbx,4)
  je ctx_go__same⸩

/-- `ctx_go__bin_mk:` (6 instructions). -/
def bBinMk : Program := ⸨prog|
ctx_go__bin_mk:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne ctx_go__bin_pi
  callq st_mk_lam
  jmp ctx_go__out5⸩

/-- `ctx_go__bin_pi:` (2 instructions). -/
def b16 : Program := ⸨prog|
ctx_go__bin_pi:
  callq st_mk_pi
  jmp ctx_go__out5⸩

/-- `ctx_go__let:` (13 instructions). -/
def b17 : Program := ⸨prog|
ctx_go__let:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl 8(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__let_t
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__let_t
  movq %rbp, %rsi
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__let_t:` (9 instructions). -/
def b18 : Program := ⸨prog|
ctx_go__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__let_v
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__let_v
  movq %rbp, %rsi
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__let_v:` (12 instructions). -/
def b19 : Program := ⸨prog|
ctx_go__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rsi
  cmpq $2147483647, %rsi
  jae cl_exhausted
  movl 24(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__let_b
  testl $256, 0(%r15,%rdi,4)
  je ctx_go__let_b
  callq ctx_go
  movl %eax, %edi⸩

/-- `ctx_go__let_b:` (4 instructions). -/
def b20 : Program := ⸨prog|
ctx_go__let_b:
  cmpq %r12, 8(%r15,%rbx,4)
  jne ctx_go__let_mk
  cmpl %edi, 24(%r15,%rbx,4)
  je ctx_go__same⸩

/-- `ctx_go__let_mk:` (6 instructions). -/
def bLetMk : Program := ⸨prog|
ctx_go__let_mk:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp ctx_go__out5⸩

/-- `ctx_go__proj:` (15 instructions). -/
def b21 : Program := ⸨prog|
ctx_go__proj:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  cmpl 3680(%r14), %edi
  jb ctx_go__same
  callq ctx_go
  cmpl %eax, 12(%r15,%rbx,4)
  je ctx_go__same
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp ctx_go__out5⸩

/-- `ctx_go__ask:` (23 instructions). -/
def bAsk : Program := ⸨prog|
ctx_go__ask:
  leal -1(%r13), %r8d
  cmpl $65535, %r8d
  jae ctx_go__walk
  movl $0, 3684(%r14)
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdi
  pushq %rsi
  pushq %rdx
  pushq %rcx
  callq ctx_place
  popq %rcx
  popq %rdx
  popq %rsi
  popq %rdi
  cmpl %r13d, %eax
  jb ctx_go__none
  movl $48, 3660(%r14)
  testl %eax, %eax
  jns ctx_go__asked
  cmpl $-1, 3908(%r14)
  je cl_exhausted
  movl $-1, 3684(%r14)⸩

/-- `ctx_go__asked:` (2 instructions). -/
def bAsked : Program := ⸨prog|
ctx_go__asked:
  movl 0(%r15,%rdi,4), %eax
  jmp ctx_go__walk⸩

/-- `ctx_go__none:` (3 instructions). -/
def bNone : Program := ⸨prog|
ctx_go__none:
  movl $8, 3660(%r14)
  movl %edi, %eax
  retq⸩

def bNoneF : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax⸩

def code : Program := o0 ++ oTop ++ oFv ++ oFvd ++ oFirst ++ oPut ++ oMin ++ oAgain ++ oNamed ++ oHi ++ oLeast ++ oAdj ++ oOff ++ oOffn ++ oFill ++ oFar ++ c0 ++ cLow ++ cRun ++ cRet ++ cFar ++ cWrap ++ b5 ++ b6 ++ bWalk ++ b7 ++ b8 ++ bAppMk ++ b9 ++ bOut2 ++ bSame ++ bOut5 ++ b10 ++ b11 ++ bFvb ++ bNum ++ b12 ++ b13 ++ b14 ++ b15 ++ bBinMk ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ bLetMk ++ b21 ++ bAsk ++ bAsked ++ bNone ++ bNoneF

end ConLecheX86.F2.Prove.Walk.CtxCode
