import ConLecheX86.Prove.F10.BiInit.Code

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F10.BiInit

open ConLecheX86.Prove.F10.BiInit (bEntry b_copy b_lit b_app b_pi b_lam b_const b_bvar b_nstr b_str b_llist
  b_sort b_lparam b_lsucc b_lmax b_fvar b_nanon b_lzero b_put b_next b_done b_bad)

/-- The loop head: the done test, the decode of the step word, the dispatch to the twenty arms. -/
def b_loop : Program := ⸨prog|
  bi_init__loop:
  cmpq %r13, %r12
  jae bi_init__done
  movq (%rbx, %r12, 8), %rax
  movq %rax, %rbp
  shrq $8, %rbp
  movzx %bp, %ebp
  cmpl $4096, %ebp
  jae bi_init__bad
  movq %rax, %rdi
  shrq $24, %rdi
  andl $1048575, %edi
  movq %rax, %rsi
  shrq $44, %rsi
  movzx %al, %ecx
  cmpl $16, %ecx
  jz bi_init__copy
  cmpl $13, %ecx
  jz bi_init__app
  cmpl $17, %ecx
  jz bi_init__lit
  cmpl $15, %ecx
  jz bi_init__pi
  cmpl $14, %ecx
  jz bi_init__lam
  cmpl $10, %ecx
  jz bi_init__const
  cmpl $11, %ecx
  jz bi_init__bvar
  cmpl $3, %ecx
  jz bi_init__nstr
  cmpl $1, %ecx
  jz bi_init__str
  cmpl $8, %ecx
  jz bi_init__llist
  cmpl $9, %ecx
  jz bi_init__sort
  cmpl $7, %ecx
  jz bi_init__lparam
  cmpl $5, %ecx
  jz bi_init__lsucc
  cmpl $6, %ecx
  jz bi_init__lmax
  cmpl $12, %ecx
  jz bi_init__fvar
  cmpl $18, %ecx
  jz bi_init__flag
  cmpl $2, %ecx
  jz bi_init__nanon
  cmpl $4, %ecx
  jz bi_init__lzero
  cmpl $19, %ecx
  jz bi_init__proj0
  cmpl $20, %ecx
  jz bi_init__natlit
  jmp bi_init__bad⸩

/-- The PROJ arm (op 19): `H[dst] := st_mk_proj(H[a], 0, H[b])`. -/
def b_proj0 : Program := ⸨prog|
  bi_init__proj0:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %edx
  xorl %esi, %esi
  call st_mk_proj
  jmp bi_init__put⸩

/-- The NATLIT arm (op 20): `H[dst] := st_mk_natlit(a + b)`. -/
def b_natlit : Program := ⸨prog|
  bi_init__natlit:
  addq %rsi, %rdi
  call st_mk_natlit
  jmp bi_init__put⸩

def b_flag : Program := ⸨prog|
  bi_init__flag:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $255, %esi
  ja bi_init__bad
  movl 8192(%r14, %rdi, 4), %eax
  movzbl (%r15, %rax, 4), %ecx
  cmpl $24, %ecx
  jb bi_init__bad
  cmpl $26, %ecx
  ja bi_init__bad
  movb %sil, 20(%r15, %rax, 4)
  jmp bi_init__next⸩

def code : Program :=
  bEntry ++ b_loop ++ b_copy ++ b_lit ++ b_app ++ b_pi ++ b_lam ++ b_const ++ b_bvar ++ b_nstr ++ b_str ++ b_llist ++
    b_sort ++ b_lparam ++ b_lsucc ++ b_lmax ++ b_fvar ++ b_nanon ++ b_lzero ++ b_proj0 ++
    b_natlit ++ b_flag ++ b_put ++ b_next ++ b_done ++
    b_bad

end ConLecheX86.F2.Prove.F10.BiInit
