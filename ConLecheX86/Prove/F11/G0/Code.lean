import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.G0.StripCode

end ConLecheX86.Prove.F11.G0.StripCode

namespace ConLecheX86.Prove.F11.G0.PiBindersCode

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

end ConLecheX86.Prove.F11.G0.StructUsedLaterCode

namespace ConLecheX86.Prove.F11.G0.FormerShapeCode

end ConLecheX86.Prove.F11.G0.FormerShapeCode
