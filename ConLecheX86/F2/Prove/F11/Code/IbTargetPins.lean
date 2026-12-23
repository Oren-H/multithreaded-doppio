import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Code.IbTargetPins

/-- `ib_target_pins:` (10 instructions). -/
def b0 : Program := ⸨prog|
ib_target_pins:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $40, %rsp
  movq %rdi, %rbx
  movq 944(%r14), %rax
  movq %rax, 16(%rsp)
  movq 64(%rbx), %r12
  movl 8(%rbx), %ebp⸩

/-- `ib_target_pins__lps:` (14 instructions). -/
def b1 : Program := ⸨prog|
ib_target_pins__lps:
  testl %ebp, %ebp
  je ib_target_pins__lpsend
  movq 24(%r12), %rdi
  movl 0(%rdi), %esi
  addq $4, %rdi
  testl $1, 24(%rbx)
  je ib_target_pins__lpscmp
  testl %esi, %esi
  je cl_reject
  movl 0(%rdi), %eax
  cmpl 16(%rbx), %eax
  jne cl_reject
  addq $4, %rdi
  subl $1, %esi⸩

/-- `ib_target_pins__lpscmp:` (9 instructions). -/
def b2 : Program := ⸨prog|
ib_target_pins__lpscmp:
  movq 32(%rbx), %rdx
  movl 0(%rdx), %ecx
  addq $4, %rdx
  callq lps_eq
  testl %eax, %eax
  je cl_reject
  addq $48, %r12
  subl $1, %ebp
  jmp ib_target_pins__lps⸩

/-- `ib_target_pins__lpsend:` (2 instructions). -/
def b3 : Program := ⸨prog|
ib_target_pins__lpsend:
  movq 64(%rbx), %r12
  movl 8(%rbx), %ebp⸩

/-- `ib_target_pins__res:` (78 instructions). -/
def b4 : Program := ⸨prog|
ib_target_pins__res:
  testl %ebp, %ebp
  je ib_target_pins__resend
  movl 0(%r12), %eax
  cmpl 8204(%r14), %eax
  je cl_reject
  cmpl 8208(%r14), %eax
  je cl_reject
  cmpl 8212(%r14), %eax
  je cl_reject
  cmpl 8256(%r14), %eax
  je cl_reject
  cmpl 8260(%r14), %eax
  je cl_reject
  cmpl 8264(%r14), %eax
  je cl_reject
  cmpl 8268(%r14), %eax
  je cl_reject
  cmpl 8272(%r14), %eax
  je cl_reject
  cmpl 8592(%r14), %eax
  je cl_reject
  cmpl 8568(%r14), %eax
  je cl_reject
  cmpl 8572(%r14), %eax
  je cl_reject
  cmpl 8576(%r14), %eax
  je cl_reject
  cmpl 8580(%r14), %eax
  je cl_reject
  cmpl 8584(%r14), %eax
  je cl_reject
  cmpl 8588(%r14), %eax
  je cl_reject
  cmpl 8596(%r14), %eax
  je cl_reject
  cmpl 8600(%r14), %eax
  je cl_reject
  cmpl 8280(%r14), %eax
  je cl_reject
  cmpl 8300(%r14), %eax
  je cl_reject
  cmpl 8304(%r14), %eax
  je cl_reject
  cmpl 8308(%r14), %eax
  je cl_reject
  cmpl 8312(%r14), %eax
  je cl_reject
  cmpl 8316(%r14), %eax
  je cl_reject
  cmpl 8320(%r14), %eax
  je cl_reject
  cmpl 8324(%r14), %eax
  je cl_reject
  cmpl 8328(%r14), %eax
  je cl_reject
  cmpl 8332(%r14), %eax
  je cl_reject
  cmpl 8336(%r14), %eax
  je cl_reject
  cmpl 8340(%r14), %eax
  je cl_reject
  cmpl 8344(%r14), %eax
  je cl_reject
  cmpl 8348(%r14), %eax
  je cl_reject
  cmpl 8352(%r14), %eax
  je cl_reject
  cmpl 8356(%r14), %eax
  je cl_reject
  cmpl 8360(%r14), %eax
  je cl_reject
  cmpl 8364(%r14), %eax
  je cl_reject
  cmpl 8368(%r14), %eax
  je cl_reject
  addq $48, %r12
  subl $1, %ebp
  jmp ib_target_pins__res⸩

/-- `ib_target_pins__resend:` (6 instructions). -/
def b5 : Program := ⸨prog|
ib_target_pins__resend:
  movl 0(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  movq 48(%rbx), %r12
  xorl %ebp, %ebp⸩

/-- `ib_target_pins__want:` (14 instructions). -/
def b6 : Program := ⸨prog|
ib_target_pins__want:
  cmpl 0(%rbx), %ebp
  jae ib_target_pins__wantend
  movl $0x00636572, 0(%rsp)
  movq %rsp, %rdi
  movl $3, %esi
  callq st_intern_str
  movl 0(%r12), %edi
  movq %rax, %rsi
  callq st_mk_nstr
  movq 24(%rsp), %rcx
  movl %eax, 0(%rcx,%rbp,4)
  addq $40, %r12
  addl $1, %ebp
  jmp ib_target_pins__want⸩

/-- `ib_target_pins__wantend:` (4 instructions). -/
def b7 : Program := ⸨prog|
ib_target_pins__wantend:
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx
  movl 0(%rbx), %edx
  xorl %eax, %eax⸩

/-- `ib_target_pins__ownn:` (5 instructions). -/
def b8 : Program := ⸨prog|
ib_target_pins__ownn:
  testl %ecx, %ecx
  je ib_target_pins__ownnend
  cmpl %edx, 16(%rsi)
  jae ib_target_pins__ownnext
  addl $1, %eax⸩

/-- `ib_target_pins__ownnext:` (3 instructions). -/
def b9 : Program := ⸨prog|
ib_target_pins__ownnext:
  addq $48, %rsi
  subl $1, %ecx
  jmp ib_target_pins__ownn⸩

/-- `ib_target_pins__ownnend:` (4 instructions). -/
def b10 : Program := ⸨prog|
ib_target_pins__ownnend:
  cmpl %edx, %eax
  jne cl_reject
  movq 24(%rsp), %rdi
  xorl %r8d, %r8d⸩

/-- `ib_target_pins__wantall:` (5 instructions). -/
def b11 : Program := ⸨prog|
ib_target_pins__wantall:
  cmpl %edx, %r8d
  jae ib_target_pins__wantallend
  movl 0(%rdi,%r8,4), %eax
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx⸩

/-- `ib_target_pins__wantscan:` (6 instructions). -/
def b12 : Program := ⸨prog|
ib_target_pins__wantscan:
  testl %ecx, %ecx
  je cl_reject
  cmpl %edx, 16(%rsi)
  jae ib_target_pins__wantscannext
  cmpl 0(%rsi), %eax
  je ib_target_pins__wantfound⸩

/-- `ib_target_pins__wantscannext:` (3 instructions). -/
def b13 : Program := ⸨prog|
ib_target_pins__wantscannext:
  addq $48, %rsi
  subl $1, %ecx
  jmp ib_target_pins__wantscan⸩

/-- `ib_target_pins__wantfound:` (2 instructions). -/
def b14 : Program := ⸨prog|
ib_target_pins__wantfound:
  addl $1, %r8d
  jmp ib_target_pins__wantall⸩

/-- `ib_target_pins__wantallend:` (2 instructions). -/
def b15 : Program := ⸨prog|
ib_target_pins__wantallend:
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx⸩

/-- `ib_target_pins__gotall:` (6 instructions). -/
def b16 : Program := ⸨prog|
ib_target_pins__gotall:
  testl %ecx, %ecx
  je ib_target_pins__gotallend
  cmpl %edx, 16(%rsi)
  jae ib_target_pins__gotnext
  movl 0(%rsi), %eax
  xorl %r8d, %r8d⸩

/-- `ib_target_pins__gotscan:` (6 instructions). -/
def b17 : Program := ⸨prog|
ib_target_pins__gotscan:
  cmpl %edx, %r8d
  jae cl_reject
  cmpl 0(%rdi,%r8,4), %eax
  je ib_target_pins__gotnext
  addl $1, %r8d
  jmp ib_target_pins__gotscan⸩

/-- `ib_target_pins__gotnext:` (3 instructions). -/
def b18 : Program := ⸨prog|
ib_target_pins__gotnext:
  addq $48, %rsi
  subl $1, %ecx
  jmp ib_target_pins__gotall⸩

/-- `ib_target_pins__gotallend:` (5 instructions). -/
def b19 : Program := ⸨prog|
ib_target_pins__gotallend:
  movl 0(%rbx), %eax
  testl %eax, %eax
  jne ib_target_pins__n0mem
  callq st_mk_nanon
  jmp ib_target_pins__n0done⸩

/-- `ib_target_pins__n0mem:` (2 instructions). -/
def b20 : Program := ⸨prog|
ib_target_pins__n0mem:
  movq 48(%rbx), %rax
  movl 0(%rax), %eax⸩

/-- `ib_target_pins__n0done:` (8 instructions). -/
def b21 : Program := ⸨prog|
ib_target_pins__n0done:
  movl %eax, 32(%rsp)
  movl 8(%rbx), %r13d
  subl 0(%rbx), %r13d
  movl %r13d, %edi
  shlq $2, %rdi
  callq ib_alloc
  movq %rax, 24(%rsp)
  xorl %ebp, %ebp⸩

/-- `ib_target_pins__mk:` (5 instructions). -/
def b22 : Program := ⸨prog|
ib_target_pins__mk:
  cmpl %r13d, %ebp
  jae ib_target_pins__mkend
  leal 1(%rbp), %eax
  leaq 16(%rsp), %rdi
  movl $10, %ecx⸩

/-- `ib_target_pins__dig:` (19 instructions). -/
def b23 : Program := ⸨prog|
ib_target_pins__dig:
  xorl %edx, %edx
  divl %ecx
  addl $48, %edx
  subq $1, %rdi
  movb %dl, 0(%rdi)
  testl %eax, %eax
  jne ib_target_pins__dig
  subq $4, %rdi
  movl $0x5f636572, 0(%rdi)
  leaq 16(%rsp), %rsi
  subq %rdi, %rsi
  callq st_intern_str
  movl 32(%rsp), %edi
  movq %rax, %rsi
  callq st_mk_nstr
  movq 24(%rsp), %rcx
  movl %eax, 0(%rcx,%rbp,4)
  addl $1, %ebp
  jmp ib_target_pins__mk⸩

/-- `ib_target_pins__mkend:` (3 instructions). -/
def b24 : Program := ⸨prog|
ib_target_pins__mkend:
  movq 24(%rsp), %rdi
  movl 0(%rbx), %edx
  xorl %r8d, %r8d⸩

/-- `ib_target_pins__auxall:` (5 instructions). -/
def b25 : Program := ⸨prog|
ib_target_pins__auxall:
  cmpl %r13d, %r8d
  jae ib_target_pins__auxallend
  movl 0(%rdi,%r8,4), %eax
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx⸩

/-- `ib_target_pins__auxscan:` (6 instructions). -/
def b26 : Program := ⸨prog|
ib_target_pins__auxscan:
  testl %ecx, %ecx
  je cl_reject
  cmpl %edx, 16(%rsi)
  jb ib_target_pins__auxscannext
  cmpl 0(%rsi), %eax
  je ib_target_pins__auxfound⸩

/-- `ib_target_pins__auxscannext:` (3 instructions). -/
def b27 : Program := ⸨prog|
ib_target_pins__auxscannext:
  addq $48, %rsi
  subl $1, %ecx
  jmp ib_target_pins__auxscan⸩

/-- `ib_target_pins__auxfound:` (2 instructions). -/
def b28 : Program := ⸨prog|
ib_target_pins__auxfound:
  addl $1, %r8d
  jmp ib_target_pins__auxall⸩

/-- `ib_target_pins__auxallend:` (2 instructions). -/
def b29 : Program := ⸨prog|
ib_target_pins__auxallend:
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx⸩

/-- `ib_target_pins__gaall:` (6 instructions). -/
def b30 : Program := ⸨prog|
ib_target_pins__gaall:
  testl %ecx, %ecx
  je ib_target_pins__gaallend
  cmpl %edx, 16(%rsi)
  jb ib_target_pins__ganext
  movl 0(%rsi), %eax
  xorl %r8d, %r8d⸩

/-- `ib_target_pins__gascan:` (6 instructions). -/
def b31 : Program := ⸨prog|
ib_target_pins__gascan:
  cmpl %r13d, %r8d
  jae cl_reject
  cmpl 0(%rdi,%r8,4), %eax
  je ib_target_pins__ganext
  addl $1, %r8d
  jmp ib_target_pins__gascan⸩

/-- `ib_target_pins__ganext:` (3 instructions). -/
def b32 : Program := ⸨prog|
ib_target_pins__ganext:
  addq $48, %rsi
  subl $1, %ecx
  jmp ib_target_pins__gaall⸩

/-- `ib_target_pins__gaallend:` (6 instructions). -/
def b33 : Program := ⸨prog|
ib_target_pins__gaallend:
  movl 8(%rbx), %edi
  shlq $2, %rdi
  callq ib_alloc
  movq 64(%rbx), %rsi
  movl 8(%rbx), %ecx
  xorl %r8d, %r8d⸩

/-- `ib_target_pins__nd:` (7 instructions). -/
def b34 : Program := ⸨prog|
ib_target_pins__nd:
  cmpl %ecx, %r8d
  jae ib_target_pins__ndend
  movl 0(%rsi), %edx
  movl %edx, 0(%rax,%r8,4)
  addq $48, %rsi
  addl $1, %r8d
  jmp ib_target_pins__nd⸩

/-- `ib_target_pins__ndend:` (25 instructions). -/
def b35 : Program := ⸨prog|
ib_target_pins__ndend:
  movq %rax, %rdi
  movl %ecx, %esi
  callq ib_name_nodup
  testl %eax, %eax
  je cl_reject
  movq 40(%rbx), %rsi
  movq 0(%rsi), %rax
  movzwl %ax, %r8d
  cmpl 0(%rbx), %r8d
  jne cl_reject
  movq %rax, %rdx
  shrq $32, %rdx
  movzwl %dx, %edx
  cmpl 8(%rbx), %edx
  jne cl_reject
  shrq $16, %rax
  movzwl %ax, %r9d
  cmpl 4(%rbx), %r9d
  jne cl_reject
  imulq $4, %r8, %r8
  leaq 8(%rsi,%r8,8), %rsi
  movq 56(%rbx), %rdi
  movl $4, %r10d
  shlq $3, %r10
  xorl %ecx, %ecx⸩

/-- `ib_target_pins__ctor:` (9 instructions). -/
def b36 : Program := ⸨prog|
ib_target_pins__ctor:
  cmpl %r9d, %ecx
  jae ib_target_pins__ctorend
  movl 0(%rdi), %eax
  cmpl 8(%rsi), %eax
  jne cl_reject
  addq $24, %rdi
  addq %r10, %rsi
  addl $1, %ecx
  jmp ib_target_pins__ctor⸩

/-- `ib_target_pins__ctorend:` (8 instructions). -/
def b37 : Program := ⸨prog|
ib_target_pins__ctorend:
  movq 16(%rsp), %rax
  movq %rax, 944(%r14)
  addq $40, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37

end ConLecheX86.F2.Prove.F11.Code.IbTargetPins
