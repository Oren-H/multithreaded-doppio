import ConLecheX86Text.F11G0_1
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G0.StripCode

def b0 : Program := ⸨prog|
ib_strip_pis:
  movl $7, %edx
  movl $1, %ecx
  jmp ib_strip_go⸩

def b1 : Program := ⸨prog|
ib_strip_lams:
  movl $6, %edx
  movl $1, %ecx
  jmp ib_strip_go⸩

def b2 : Program := ⸨prog|
ib_strip_pis_body:
  movl $7, %edx
  xorl %ecx, %ecx
  jmp ib_strip_go⸩

def b3 : Program := ⸨prog|
ib_strip_lams_body:
  movl $6, %edx
  xorl %ecx, %ecx
  jmp ib_strip_go⸩

def b4 : Program := ⸨prog|
ib_strip_go:
  movq 944(%r14), %r8
  movq %r8, %r9⸩

def b5 : Program := ⸨prog|
ib_strip_go__loop:
  testq %rdi, %rdi
  je ib_strip_go__done
  movzbl 0(%r15,%rsi,8), %eax
  cmpl %edx, %eax
  jne ib_strip_go__none
  testl %ecx, %ecx
  je ib_strip_go__next
  movq 952(%r14), %rax
  subq %r9, %rax
  cmpq $4, %rax
  jb cl_exhausted
  movl 8(%r15,%rsi,8), %eax
  movl %eax, (%r9)
  addq $4, %r9⸩

def b6 : Program := ⸨prog|
ib_strip_go__next:
  movl 12(%r15,%rsi,8), %esi
  subq $1, %rdi
  jmp ib_strip_go__loop⸩

def b7 : Program := ⸨prog|
ib_strip_go__done:
  testl %ecx, %ecx
  je ib_strip_go__ret
  movq %r9, %rax
  andq $4, %rax
  addq %rax, %r9
  movq %r9, 944(%r14)⸩

def b8 : Program := ⸨prog|
ib_strip_go__ret:
  movl %esi, %eax
  movq %r8, %rdx
  retq⸩

def b9 : Program := ⸨prog|
ib_strip_go__none:
  xorl %eax, %eax
  retq⸩

def b10 : Program := ⸨prog|
ib_pi_result:
  movl %edi, %eax⸩

def b11 : Program := ⸨prog|
ib_pi_result__loop:
  cmpb $7, 0(%r15,%rax,8)
  jne ib_pi_result__done
  movl 12(%r15,%rax,8), %eax
  jmp ib_pi_result__loop⸩

def b12 : Program := ⸨prog|
ib_pi_result__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

end ConLecheX86.Prove.F11.G0.StripCode

namespace ConLecheX86.Prove.F11.G0.PiBindersCode

def b0 : Program := ⸨prog|
ib_pi_binders:
  movq 944(%r14), %r8
  movq %r8, %r9⸩

def b1 : Program := ⸨prog|
ib_pi_binders__loop:
  cmpb $7, 0(%r15,%rdi,8)
  jne ib_pi_binders__done
  movq 952(%r14), %rax
  subq %r9, %rax
  cmpq $4, %rax
  jb cl_exhausted
  movl 8(%r15,%rdi,8), %eax
  movl %eax, (%r9)
  addq $4, %r9
  movl 12(%r15,%rdi,8), %edi
  jmp ib_pi_binders__loop⸩

def b2 : Program := ⸨prog|
ib_pi_binders__done:
  movq %r9, %rcx
  subq %r8, %rcx
  shrq $2, %rcx
  movq %r9, %rax
  andq $4, %rax
  addq %rax, %r9
  movq %r9, 944(%r14)
  movl %edi, %eax
  movq %r8, %rdx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

end ConLecheX86.Prove.F11.G0.PiBindersCode

namespace ConLecheX86.Prove.F11.G0.AllocCode

def b0 : Program := ⸨prog|
ib_alloc:
  movq 944(%r14), %rax
  movq 952(%r14), %rcx
  subq %rax, %rcx
  cmpq %rdi, %rcx
  jb cl_exhausted
  leaq 7(%rdi), %rcx
  andq $-8, %rcx
  addq %rax, %rcx
  movq %rcx, 944(%r14)
  retq⸩

def code : Program := b0

/-- The blocks are the reader's reading of `ib_alloc.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G0_1.fn.ib_alloc := by rfl

end ConLecheX86.Prove.F11.G0.AllocCode

namespace ConLecheX86.Prove.F11.G0.OpenPisCode

end ConLecheX86.Prove.F11.G0.OpenPisCode

namespace ConLecheX86.Prove.F11.G0.FvarRangeCode

end ConLecheX86.Prove.F11.G0.FvarRangeCode

namespace ConLecheX86.Prove.F11.G0.NameNodupCode

def b0 : Program := ⸨prog|
ib_name_nodup:
  subq $8, %rsp
  movq %rdi, %r8
  movq %rsi, %r9⸩

def b1 : Program := ⸨prog|
ib_name_nodup__loop:
  cmpq $1, %r9
  jbe ib_name_nodup__yes
  movl (%r8), %edx
  leaq 4(%r8), %rdi
  leaq -1(%r9), %rsi
  callq lps_has
  testl %eax, %eax
  jne ib_name_nodup__no
  addq $4, %r8
  subq $1, %r9
  jmp ib_name_nodup__loop⸩

def b2 : Program := ⸨prog|
ib_name_nodup__yes:
  movl $1, %eax
  addq $8, %rsp
  retq⸩

def b3 : Program := ⸨prog|
ib_name_nodup__no:
  xorl %eax, %eax
  addq $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-- The blocks are the reader's reading of `ib_name_nodup.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G0_1.fn.ib_name_nodup := by rfl

end ConLecheX86.Prove.F11.G0.NameNodupCode

namespace ConLecheX86.Prove.F11.G0.StructUsedLaterCode

def b0 : Program := ⸨prog|
ib_struct_used_later:
  subq $8, %rsp
  movl %esi, %esi
  movl %edx, %edx
  leaq 1(%rsi,%rdx), %rax
  movl %edi, %esi
  movq %rax, %rdi
  callq ib_strip_pis_body
  addq $8, %rsp
  testl %eax, %eax
  je ib_struct_used_later__no
  movl %eax, %esi
  xorl %edi, %edi
  jmp has_loose_bvar⸩

def b1 : Program := ⸨prog|
ib_struct_used_later__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1

/-- The blocks are the reader's reading of `ib_struct_used_later.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.F11G0_1.fn.ib_struct_used_later := by rfl

end ConLecheX86.Prove.F11.G0.StructUsedLaterCode

namespace ConLecheX86.Prove.F11.G0.FormerShapeCode

end ConLecheX86.Prove.F11.G0.FormerShapeCode
