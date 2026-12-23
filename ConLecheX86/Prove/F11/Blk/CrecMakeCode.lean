import Kraken.X64.Parser
import ConLecheX86Text.F11Crec1

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Prove.F11.Blk.CrecMakeCode

def b0 : Program := ⸨prog|
ib_crec_make:
  movq 16(%rsi), %rcx
  movl (%rcx), %r11d
  addq $2, %r11
  shrq %r11
  addq $6, %r11
  cmpb $4, 0(%rsi)
  je ib_crec_make__szind
  cmpb $6, 0(%rsi)
  jne ib_crec_make__room
  movl 40(%rsi), %ecx
  leaq (%r11,%rcx,2), %r11
  movq 48(%rsi), %rcx
  testq %rcx, %rcx
  je ib_crec_make__room
  movl 4(%rcx), %edx
  addq $3, %rdx
  shrq %rdx
  addq %rdx, %r11
  cmpb $1, (%rcx)
  jne ib_crec_make__room
  movl (%rcx,%rdx,8), %edx
  addq $2, %rdx
  shrq %rdx
  addq %rdx, %r11
  jmp ib_crec_make__room⸩

def b1 : Program := ⸨prog|
ib_crec_make__szind:
  movq 32(%rsi), %rcx
  movl (%rcx), %edx
  addq $2, %rdx
  shrq %rdx
  addq %rdx, %r11
  movq 40(%rsi), %rcx
  movl (%rcx), %edx
  addq $2, %rdx
  shrq %rdx
  addq %rdx, %r11
  testl %edi, %edi
  je ib_crec_make__room
  movq 48(%rsi), %rcx
  testq %rcx, %rcx
  je ib_crec_make__room
  movl 4(%rcx), %edx
  addq $5, %rdx
  shrq %rdx
  addq %rdx, %r11⸩

def b2 : Program := ⸨prog|
ib_crec_make__room:
  testl %edi, %edi
  jne ib_crec_make__env
  movq 1392(%r14), %r10
  movq 544(%r14), %rax
  leaq 544(%r14), %r8
  movq %rax, %rdx
  subq %r10, %rdx
  movl $201326592, %ecx
  subq %rdx, %rcx
  jmp ib_crec_make__test⸩

def b3 : Program := ⸨prog|
ib_crec_make__env:
  movq 1248(%r14), %r10
  movq 1256(%r14), %rax
  leaq 1256(%r14), %r8
  movq 1264(%r14), %rcx
  subq %rax, %rcx⸩

def b4 : Program := ⸨prog|
ib_crec_make__test:
  shrq $3, %rcx
  cmpq %r11, %rcx
  jb cl_exhausted
  leaq (%rax,%r11,8), %rcx
  movq %rcx, (%r8)
  movl 0(%rsi), %ecx
  shlq $32, %r11
  orq %r11, %rcx
  movq %rcx, 0(%rax)
  leaq 48(%rax), %r9
  movq %r9, %rcx
  subq %r10, %rcx
  shrq $3, %rcx
  shlq $32, %rcx
  movl 8(%rsi), %edx
  orq %rdx, %rcx
  movq %rcx, 8(%rax)
  movq 24(%rsi), %rcx
  movq %rcx, 24(%rax)
  movq 16(%rsi), %rcx
  movl (%rcx), %r8d
  addq $1, %r8
  xorl %edx, %edx⸩

def b5 : Program := ⸨prog|
ib_crec_make__lps:
  movl (%rcx,%rdx,4), %r11d
  movl %r11d, (%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__lps
  testb $1, %dl
  je ib_crec_make__lpse
  movl $0, (%r9,%rdx,4)
  addq $1, %rdx⸩

def b6 : Program := ⸨prog|
ib_crec_make__lpse:
  leaq (%r9,%rdx,4), %r9
  cmpb $4, 0(%rsi)
  je ib_crec_make__ind
  cmpb $6, 0(%rsi)
  je ib_crec_make__rec
  movl 12(%rsi), %ecx
  movl 32(%rsi), %edx
  shlq $32, %rdx
  orq %rdx, %rcx
  movq %rcx, 16(%rax)
  movq $0, 32(%rax)
  movq $0, 40(%rax)
  retq⸩

def b7 : Program := ⸨prog|
ib_crec_make__ind:
  movl 12(%rsi), %ecx
  movq %rcx, 16(%rax)
  movq %r9, %rcx
  subq %r10, %rcx
  shrq $3, %rcx
  movl %ecx, 32(%rax)
  movq 32(%rsi), %rcx
  movl (%rcx), %r8d
  addq $1, %r8
  xorl %edx, %edx⸩

def b8 : Program := ⸨prog|
ib_crec_make__all:
  movl (%rcx,%rdx,4), %r11d
  movl %r11d, (%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__all
  testb $1, %dl
  je ib_crec_make__alle
  movl $0, (%r9,%rdx,4)
  addq $1, %rdx⸩

def b9 : Program := ⸨prog|
ib_crec_make__alle:
  leaq (%r9,%rdx,4), %r9
  movq %r9, %rcx
  subq %r10, %rcx
  shrq $3, %rcx
  movl %ecx, 36(%rax)
  movq 40(%rsi), %rcx
  movl (%rcx), %r8d
  addq $1, %r8
  xorl %edx, %edx⸩

def b10 : Program := ⸨prog|
ib_crec_make__ctors:
  movl (%rcx,%rdx,4), %r11d
  movl %r11d, (%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__ctors
  testb $1, %dl
  je ib_crec_make__ctorse
  movl $0, (%r9,%rdx,4)
  addq $1, %rdx⸩

def b11 : Program := ⸨prog|
ib_crec_make__ctorse:
  leaq (%r9,%rdx,4), %r9
  testl %edi, %edi
  je ib_crec_make__nopt
  movq 48(%rsi), %rcx
  testq %rcx, %rcx
  je ib_crec_make__nopt
  movq %r9, %rdx
  subq %r10, %rdx
  shrq $3, %rdx
  movq %rdx, 40(%rax)
  movq (%rcx), %rdx
  movq %rdx, (%r9)
  movl 8(%rcx), %edx
  movq %rdx, 8(%r9)
  movl 4(%rcx), %r8d
  xorl %edx, %edx
  testq %r8, %r8
  je ib_crec_make__pte⸩

def b12 : Program := ⸨prog|
ib_crec_make__pt:
  movl 16(%rcx,%rdx,4), %r11d
  movl %r11d, 16(%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__pt⸩

def b13 : Program := ⸨prog|
ib_crec_make__pte:
  testb $1, %dl
  je ib_crec_make__ret
  movl $0, 16(%r9,%rdx,4)
  retq⸩

def b14 : Program := ⸨prog|
ib_crec_make__nopt:
  movq $0, 40(%rax)
  retq⸩

def b15 : Program := ⸨prog|
ib_crec_make__rec:
  movl 12(%rsi), %ecx
  movq %rcx, 16(%rax)
  movq $0, 40(%rax)
  movl 40(%rsi), %r8d
  movq %r9, %rcx
  subq %r10, %rcx
  shrq $3, %rcx
  movq %rcx, %rdx
  shlq $32, %rdx
  orq %r8, %rdx
  movq %rdx, 32(%rax)
  xorl %edi, %edi
  cmpq $0, 48(%rsi)
  je ib_crec_make__nofire
  leaq (%rcx,%r8,2), %rdi
  shlq $32, %rdi⸩

def b16 : Program := ⸨prog|
ib_crec_make__nofire:
  addq %r8, %r8
  movq 32(%rsi), %rcx
  xorl %edx, %edx
  testq %r8, %r8
  je ib_crec_make__rulese⸩

def b17 : Program := ⸨prog|
ib_crec_make__rules:
  movq (%rcx,%rdx,8), %r11
  movq %r11, (%r9,%rdx,8)
  movl 8(%rcx,%rdx,8), %r11d
  orq %rdi, %r11
  movq %r11, 8(%r9,%rdx,8)
  addq $2, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__rules⸩

def b18 : Program := ⸨prog|
ib_crec_make__rulese:
  leaq (%r9,%rdx,8), %r9
  movq 48(%rsi), %rcx
  testq %rcx, %rcx
  je ib_crec_make__ret
  movq (%rcx), %rdx
  movq %rdx, (%r9)
  movl 4(%rcx), %r8d
  xorl %edx, %edx
  testq %r8, %r8
  je ib_crec_make__lve⸩

def b19 : Program := ⸨prog|
ib_crec_make__lv:
  movl 8(%rcx,%rdx,4), %r11d
  movl %r11d, 8(%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__lv⸩

def b20 : Program := ⸨prog|
ib_crec_make__lve:
  testb $1, %dl
  je ib_crec_make__lvp
  movl $0, 8(%r9,%rdx,4)
  addq $1, %rdx⸩

def b21 : Program := ⸨prog|
ib_crec_make__lvp:
  cmpb $1, (%rcx)
  jne ib_crec_make__ret
  leaq 8(%rcx,%rdx,4), %rcx
  leaq 8(%r9,%rdx,4), %r9
  movl (%rcx), %r8d
  addq $1, %r8
  xorl %edx, %edx⸩

def b22 : Program := ⸨prog|
ib_crec_make__pins:
  movl (%rcx,%rdx,4), %r11d
  movl %r11d, (%r9,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne ib_crec_make__pins
  testb $1, %dl
  je ib_crec_make__ret
  movl $0, (%r9,%rdx,4)⸩

def b23 : Program := ⸨prog|
ib_crec_make__ret:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23

set_option maxRecDepth 16384 in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F11Crec1.fn.ib_crec_make := by rfl

end ConLecheX86.Prove.F11.Blk.CrecMakeCode
