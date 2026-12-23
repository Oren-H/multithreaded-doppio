import ConLecheX86Text.F11Gen1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP

namespace ConLecheX86.Prove.F11.G4.PiecesCode

def p0 : Program := ⸨prog|
ib_gen_get_d:
  cmpq %rsi, %rdx
  jae ib_gen_get_d__def
  movl 0(%rdi,%rdx,4), %eax
  retq⸩

def p1 : Program := ⸨prog|
ib_gen_get_d__def:
  subq $8, %rsp
  xorl %edi, %edi
  callq st_mk_bvar
  addq $8, %rsp
  retq⸩

def p2 : Program := ⸨prog|
ib_gen_binders:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  leaq 0(,%rsi,4), %rdi
  callq ib_alloc
  movq %rax, %r12
  xorl %ecx, %ecx⸩

def p3 : Program := ⸨prog|
ib_gen_binders__loop:
  cmpq %rbp, %rcx
  je ib_gen_binders__done
  movl 0(%rbx,%rcx,4), %edx
  movzbl 0(%r15,%rdx,8), %esi
  cmpl $2, %esi
  jne ib_gen_binders__keep
  movl 12(%r15,%rdx,8), %edx⸩

def p4 : Program := ⸨prog|
ib_gen_binders__keep:
  movl %edx, 0(%r12,%rcx,4)
  addq $1, %rcx
  jmp ib_gen_binders__loop⸩

def p5 : Program := ⸨prog|
ib_gen_binders__done:
  movq %r12, %rax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def p6 : Program := ⸨prog|
ib_gen_slot_var:
  pushq %rbx
  movl 0(%rdi), %ebx
  addq %rsi, %rbx
  callq st_mk_lzero
  movl %eax, %edi
  callq st_mk_sort
  movl %eax, %esi
  movq %rbx, %rdi
  callq st_mk_fvar
  popq %rbx
  retq⸩

def p7 : Program := ⸨prog|
ib_gen_mot_var:
  movq 32(%rdi), %rax
  movl 0(%rax), %r8d
  movq 8(%rax), %r9
  xorl %ecx, %ecx
  xorl %edx, %edx⸩

def p8 : Program := ⸨prog|
ib_gen_mot_var__loop:
  cmpq %r8, %rcx
  je ib_gen_mot_var__go
  cmpl $0, 0(%r9)
  jne ib_gen_mot_var__next
  testq %rsi, %rsi
  je ib_gen_mot_var__hit
  subq $1, %rsi⸩

def p9 : Program := ⸨prog|
ib_gen_mot_var__next:
  addq $24, %r9
  addq $1, %rcx
  jmp ib_gen_mot_var__loop⸩

def p10 : Program := ⸨prog|
ib_gen_mot_var__hit:
  movq %rcx, %rdx⸩

def p11 : Program := ⸨prog|
ib_gen_mot_var__go:
  movq %rdx, %rsi
  subq $8, %rsp
  callq ib_gen_slot_var
  addq $8, %rsp
  retq⸩

def p12 : Program := ⸨prog|
ib_tmaj_at:
  cmpq %rsi, %rdx
  jae ib_tmaj_at__def
  imulq $64, %rdx, %rax
  addq %rdi, %rax
  retq⸩

def p13 : Program := ⸨prog|
ib_tmaj_at__def:
  pushq %rbx
  pushq %rbp
  subq $24, %rsp
  callq st_mk_nanon
  movl %eax, %ebx
  leaq 0(%rsp), %rdi
  xorl %esi, %esi
  callq st_mk_llist
  movl %eax, %ebp
  movl $64, %edi
  callq ib_alloc
  movl %ebx, 0(%rax)
  movl %ebp, 4(%rax)
  movl $0, 8(%rax)
  movl $0, 12(%rax)
  movl $4294967295, 16(%rax)
  movl $0, 20(%rax)
  movq $0, 24(%rax)
  movq $0, 32(%rax)
  movq $0, 40(%rax)
  movq $0, 48(%rax)
  movl $0, 56(%rax)
  movl $0, 60(%rax)
  addq $24, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def p14 : Program := ⸨prog|
ib_gen_major:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rcx, %r12
  movq 24(%rbx), %rdi
  movl 4(%rbx), %esi
  callq ib_gen_get_d
  movq 24(%rbp), %rdi
  movl 8(%rbp), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testl %eax, %eax
  je ib_gen_major__none
  movl 12(%rbp), %edi
  movl %eax, %esi
  movq %r12, %rdx
  callq ib_open_pis
  testl %eax, %eax
  je ib_gen_major__none
  movq %rdx, %r13
  movl 0(%rbp), %edi
  movl 4(%rbp), %esi
  callq st_mk_const
  movl %eax, %edi
  movq 24(%rbp), %rsi
  xorl %edx, %edx
  movl 8(%rbp), %ecx
  callq mk_app_n
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movl 12(%rbp), %ecx
  callq mk_app_n
  movl %eax, %eax
  movq %r13, %rdx
  jmp ib_gen_major__ret⸩

def p15 : Program := ⸨prog|
ib_gen_major__none:
  xorl %eax, %eax
  xorl %edx, %edx⸩

def p16 : Program := ⸨prog|
ib_gen_major__ret:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def p17 : Program := ⸨prog|
ib_gen_motive_ty:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rdx, %r12
  movq %rsi, 0(%rsp)
  movq 16(%rbx), %rdi
  movl 4(%rbx), %esi
  movq 0(%rsp), %rdx
  callq ib_tmaj_at
  movq %rax, %rbp
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq 0(%rsp), %rdx
  movq %r12, %rcx
  callq ib_gen_major
  testl %eax, %eax
  je ib_gen_motive_ty__ret
  movq %rdx, %r13
  movl %eax, 8(%rsp)
  movl 48(%rbx), %edi
  callq st_mk_sort
  movl 8(%rsp), %edi
  movl %eax, %esi
  callq st_mk_pi
  movl %eax, 8(%rsp)
  movq %r13, %rdi
  movl 12(%rbp), %esi
  callq ib_gen_binders
  movq %rax, %rdi
  movl 12(%rbp), %esi
  movq %r12, %rdx
  movl 8(%rsp), %ecx
  callq ib_close_tele
  movl %eax, %eax⸩

def p18 : Program := ⸨prog|
ib_gen_motive_ty__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def p19 : Program := ⸨prog|
ib_gen_ih_parts:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %rax
  movq %rcx, %rsi
  movq %r8, %rdx
  movq %rax, %rdi
  callq ib_open_pis
  testl %eax, %eax
  je ib_gen_ih_parts__none
  movl %eax, %r12d
  movq %rdx, %r13
  movl %r12d, %edi
  callq spine_len
  movq %rax, 0(%rsp)
  leaq 0(,%rax,4), %rdi
  callq ib_alloc
  movq %rax, 8(%rsp)
  movl %r12d, %edi
  movq %rax, %rsi
  movq 0(%rsp), %rdx
  callq spine_fill
  xorl %ecx, %ecx
  movl 4(%rbx), %eax
  cmpq %rax, %rbp
  jae ib_gen_ih_parts__npc
  imulq $64, %rbp, %rax
  addq 16(%rbx), %rax
  movl 8(%rax), %ecx⸩

def p20 : Program := ⸨prog|
ib_gen_ih_parts__npc:
  movq 0(%rsp), %rax
  cmpq %rax, %rcx
  jbe ib_gen_ih_parts__min
  movq %rax, %rcx⸩

def p21 : Program := ⸨prog|
ib_gen_ih_parts__min:
  movq %rcx, %rbp
  movl $24, %edi
  callq ib_alloc
  movq %r13, 0(%rax)
  movq 8(%rsp), %rdx
  leaq 0(%rdx,%rbp,4), %rdx
  movq %rdx, 8(%rax)
  movq 0(%rsp), %rdx
  subq %rbp, %rdx
  movq %rdx, 16(%rax)
  jmp ib_gen_ih_parts__ret⸩

def p22 : Program := ⸨prog|
ib_gen_ih_parts__none:
  xorl %eax, %eax⸩

def p23 : Program := ⸨prog|
ib_gen_ih_parts__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 ++ p17 ++ p18 ++ p19 ++ p20 ++ p21 ++ p22 ++ p23

set_option maxRecDepth 100000 in
theorem code_eq_text : code = ConLecheX86.Text.F11Gen1.fn.ib_class_gen_pieces := by rfl

end ConLecheX86.Prove.F11.G4.PiecesCode
