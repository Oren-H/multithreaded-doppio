import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F10.BiInit

def bEntry : Program := ⸨prog|
  bi_init:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  lea bi_init__steps(%rip), %rbx
  movq bi_init__nsteps(%rip), %r13
  xorl %r12d, %r12d⸩

def b_copy : Program := ⸨prog|
  bi_init__copy:
  cmpl $4096, %edi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %eax
  jmp bi_init__put⸩

def b_lit : Program := ⸨prog|
  bi_init__lit:
  movl %edi, %eax
  jmp bi_init__put⸩

def b_app : Program := ⸨prog|
  bi_init__app:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_app
  jmp bi_init__put⸩

def b_pi : Program := ⸨prog|
  bi_init__pi:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_pi
  jmp bi_init__put⸩

def b_lam : Program := ⸨prog|
  bi_init__lam:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_lam
  jmp bi_init__put⸩

def b_const : Program := ⸨prog|
  bi_init__const:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_const
  jmp bi_init__put⸩

def b_bvar : Program := ⸨prog|
  bi_init__bvar:
  call st_mk_bvar
  jmp bi_init__put⸩

def b_nstr : Program := ⸨prog|
  bi_init__nstr:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_nstr
  jmp bi_init__put⸩

def b_str : Program := ⸨prog|
  bi_init__str:
  lea (%rdi, %rsi), %rax
  cmpq bi_init__strlen(%rip), %rax
  ja bi_init__bad
  lea bi_init__strs(%rip), %rax
  addq %rax, %rdi
  call st_intern_str
  jmp bi_init__put⸩

def b_llist : Program := ⸨prog|
  bi_init__llist:
  lea (%rdi, %rsi), %rax
  cmpq $4096, %rax
  ja bi_init__bad
  lea 8192(%r14, %rdi, 4), %rdi
  call st_mk_llist
  jmp bi_init__put⸩

def b_sort : Program := ⸨prog|
  bi_init__sort:
  cmpl $4096, %edi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  call st_mk_sort
  jmp bi_init__put⸩

def b_lparam : Program := ⸨prog|
  bi_init__lparam:
  cmpl $4096, %edi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  call st_mk_lparam
  jmp bi_init__put⸩

def b_lsucc : Program := ⸨prog|
  bi_init__lsucc:
  cmpl $4096, %edi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  call st_mk_lsucc
  jmp bi_init__put⸩

def b_lmax : Program := ⸨prog|
  bi_init__lmax:
  cmpl $4096, %edi
  jae bi_init__bad
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rdi, 4), %edi
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_lmax
  jmp bi_init__put⸩

def b_fvar : Program := ⸨prog|
  bi_init__fvar:
  cmpl $4096, %esi
  jae bi_init__bad
  movl 8192(%r14, %rsi, 4), %esi
  call st_mk_fvar
  jmp bi_init__put⸩

def b_nanon : Program := ⸨prog|
  bi_init__nanon:
  call st_mk_nanon
  jmp bi_init__put⸩

def b_lzero : Program := ⸨prog|
  bi_init__lzero:
  call st_mk_lzero
  jmp bi_init__put⸩

def b_put : Program := ⸨prog|
  bi_init__put:
  movl %eax, 8192(%r14, %rbp, 4)⸩

def b_next : Program := ⸨prog|
  bi_init__next:
  addq $1, %r12
  jmp bi_init__loop⸩

def b_done : Program := ⸨prog|
  bi_init__done:
  movl 8460(%r14), %eax
  movq %rax, 728(%r14)
  movl 8464(%r14), %eax
  movq %rax, 736(%r14)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def b_bad : Program := ⸨prog|
  bi_init__bad:
  jmp cl_exhausted⸩

end ConLecheX86.Prove.F10.BiInit
