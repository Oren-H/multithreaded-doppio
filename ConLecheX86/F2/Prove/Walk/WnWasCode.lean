import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Walk.WnWasCode

def n0 : Program := ⸨prog|
inst_rev_was_n:
  leaq (%r13,%rdi), %rdx
  movq %rbp, %rcx
  shlq $32, %rcx
  addq %rdi, %rcx
  imulq $-1640531535, %rcx, %rcx
  shrq $29, %rcx
  andl $262142, %ecx
  cmpq %rdx, 278921216(%r14,%rcx,8)
  jne inst_rev_was_n__miss
  movl 278921224(%r14,%rcx,8), %eax
  retq⸩

def n1 : Program := ⸨prog|
inst_rev_was_n__miss:
  cmpb $240, 1(%r15,%rdi,4)
  jb inst_rev_was_b__miss
  cmpb $5, 0(%r15,%rdi,4)
  jne inst_rev_was_n__notapp
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  movq %rdi, %rbx
  movl 4(%r15,%rdi,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__app_fc
  callq inst_rev_was_n⸩

def n2 : Program := ⸨prog|
inst_rev_was_n__app_fw:
  movl 8(%r15,%rbx,4), %edi
  movl %eax, %ebx
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__app_ac
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_was_n__app_av
  callq inst_rev_was_n⸩

def n3 : Program := ⸨prog|
inst_rev_was_n__app_a:
  imulq $1073741824, %rax, %rcx
  cmpl %ebx, %eax
  cmovbl %ebx, %eax
  leaq (%rbx,%rcx,4), %r9
  leaq 3(%rax), %rax
  cmpq 72(%r14), %rax
  je inst_rev_was_n__nnew
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_was_n__nbeh⸩

def n4 : Program := ⸨prog|
inst_rev_was_n__ntab:
  movabsq $21474836484, %rax
  imulq %r9, %rax
  mulq 2320(%r14)
  movq 128(%r14), %r8
  movl (%r8,%rdx,4), %eax
  cmpq %r9, 4(%r15,%rax,4)
  je inst_rev_was_n__out
  callq st_mk_app_swk⸩

def n5 : Program := ⸨prog|
inst_rev_was_n__out:
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq⸩

def n6 : Program := ⸨prog|
inst_rev_was_n__nbeh:
  cmpb $5, -12(%r15,%rax,4)
  jne inst_rev_was_n__nbeho⸩

def n7 : Program := ⸨prog|
inst_rev_was_n__nbehk:
  cmpb $5, 0(%r15,%rax,4)
  jne inst_rev_was_n__ntab
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq
  retq⸩

def n8 : Program := ⸨prog|
inst_rev_was_n__nbeho:
  movzbl -12(%r15,%rax,4), %ecx
  subl $6, %ecx
  cmpl $1, %ecx
  ja inst_rev_was_n__ntab
  jmp inst_rev_was_n__nbehk⸩

def n9 : Program := ⸨prog|
inst_rev_was_n__nnew:
  movl 0(%r15,%rbx,4), %esi
  shrq $30, %rcx
  movl 0(%r15,%rcx,4), %r10d
  movl %esi, %edx
  orl %r10d, %edx
  andl $3840, %edx
  movl %esi, %r11d
  cmpl %r10d, %esi
  cmovbl %r10d, %r11d
  cmpw %r10w, %si
  cmovbl %r10d, %esi
  andl $61440, %esi
  addw $4096, %si
  cmovbl 2360(%r14), %esi
  leal 5(%rdx,%rsi), %edx
  movw %dx, %r11w
  cmpq 88(%r14), %rax
  ja cl_exhausted
  addq $3, 72(%r14)
  movl %r11d, 0(%r15,%rax,4)
  movq %r9, 4(%r15,%rax,4)
  popq %rbx
  popq %rcx
  popq %rdx
  movq %rdx, 278921216(%r14,%rcx,8)
  movl %eax, 278921224(%r14,%rcx,8)
  retq
  retq
  retq⸩

def n10 : Program := ⸨prog|
inst_rev_was_n__app_fc:
  xchgq %rbx, %rdi
  movl 8(%r15,%rdi,4), %edi
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_was_n__app_av
  callq inst_rev_was_n
  jmp inst_rev_was_n__app_a⸩

def n11 : Program := ⸨prog|
inst_rev_was_n__app_ac:
  movl %edi, %eax
  jmp inst_rev_was_n__app_a⸩

def n12 : Program := ⸨prog|
inst_rev_was_n__app_av:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  jmp inst_rev_was_n__app_a⸩

def n16 : Program := ⸨prog|
inst_rev_was_n__notapp:
  movl 0(%r15,%rdi,4), %eax
  cmpb $6, %al
  je inst_rev_was_n__bin
  cmpb $7, %al
  je inst_rev_was_n__bin
  cmpb $1, %al
  je inst_rev_was_n__bvar
  cmpb $8, %al
  je inst_rev_was_n__let
  cmpb $11, %al
  je inst_rev_was_n__proj
  movl %edi, %eax
  retq⸩

def n17 : Program := ⸨prog|
inst_rev_was_n__bvar:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax
  retq⸩

def n20 : Program := ⸨prog|
inst_rev_was_n__bin:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 4(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__bin_t
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_was_n__bin_tv
  callq inst_rev_was_n
  movl %eax, %edi⸩

def n21 : Program := ⸨prog|
inst_rev_was_n__bin_t:
  movl %edi, %r12d
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae inst_rev_was_n__bin_e
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__bin_b
  cmpb $1, 0(%r15,%rdi,4)
  je inst_rev_was_n__bin_bv
  addq 3648(%r14), %r13
  callq inst_rev_was_n⸩

def n21z : Program := ⸨prog|
inst_rev_was_n__bin_z:
  subq 3648(%r14), %r13
  movl %eax, %edi⸩

def n22 : Program := ⸨prog|
inst_rev_was_n__bin_b:
  movl %edi, %esi
  movl %r12d, %edi
  cmpb $6, 0(%r15,%rbx,4)
  jne inst_rev_was_n__bin_pi
  callq st_mk_lam
  jmp inst_rev_was_n__out3⸩

def n23 : Program := ⸨prog|
inst_rev_was_n__bin_pi:
  callq st_mk_pi⸩

def n24 : Program := ⸨prog|
inst_rev_was_n__out3:
  popq %r12
  popq %rbp
  jmp inst_rev_was_n__out⸩

def n25 : Program := ⸨prog|
inst_rev_was_n__bin_tv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def n27 : Program := ⸨prog|
inst_rev_was_n__bin_tw:
  movl %eax, %edi
  jmp inst_rev_was_n__bin_t⸩

def n28 : Program := ⸨prog|
inst_rev_was_n__bin_bv:
  movq %rbp, %rcx
  subq 8(%r15,%rdi,4), %rcx
  movq 448(%r14), %r8
  movl -4(%r8,%rcx,4), %eax⸩

def n30 : Program := ⸨prog|
inst_rev_was_n__bin_bw:
  movl %eax, %edi
  jmp inst_rev_was_n__bin_b⸩

def n31 : Program := ⸨prog|
inst_rev_was_n__let:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 8(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__let_t
  callq inst_rev_was_n
  movl %eax, %edi⸩

def n32 : Program := ⸨prog|
inst_rev_was_n__let_t:
  movl %edi, %r12d
  movl 12(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__let_v
  callq inst_rev_was_n
  movl %eax, %edi⸩

def n33 : Program := ⸨prog|
inst_rev_was_n__let_v:
  shlq $32, %rdi
  orq %rdi, %r12
  leaq 1(%rbp), %rbp
  cmpq $65535, %rbp
  jae inst_rev_was_n__let_e
  movl 24(%r15,%rbx,4), %edi
  cmpw %bp, 2(%r15,%rdi,4)
  jbe inst_rev_was_n__let_b
  addq 3648(%r14), %r13
  callq inst_rev_was_n⸩

def n33z : Program := ⸨prog|
inst_rev_was_n__let_z:
  subq 3648(%r14), %r13
  movl %eax, %edi⸩

def n34 : Program := ⸨prog|
inst_rev_was_n__let_b:
  movl %edi, %edx
  movl %r12d, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  callq st_mk_let
  jmp inst_rev_was_n__out3⸩

def n35 : Program := ⸨prog|
inst_rev_was_n__proj:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rdx
  pushq %rcx
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movl 12(%r15,%rbx,4), %edi
  callq inst_rev_was_n
  movl %eax, %edx
  movl 8(%r15,%rbx,4), %edi
  movq 24(%r15,%rbx,4), %rsi
  callq st_mk_proj
  jmp inst_rev_was_n__out3⸩

def n36 : Program := ⸨prog|
inst_rev_was_n__bin_e:
  movl 8(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_rev_was_n__bin_b
  movq 456(%r14), %rcx
  callq inst_rev_n_old
  callq inst_rev_go_e
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  movl $2654364105, %ecx
  subq %rcx, %r13
  jmp inst_rev_was_n__bin_z⸩

def n37 : Program := ⸨prog|
inst_rev_was_n__let_e:
  movl 24(%r15,%rbx,4), %edi
  movzwl 2(%r15,%rdi,4), %eax
  cmpl $65535, %eax
  jne inst_rev_was_n__let_b
  movq 456(%r14), %rcx
  callq inst_rev_n_old
  callq inst_rev_go_e
  movl 3640(%r14), %r13d
  subq %rbp, %r13
  shlq $32, %r13
  movl $2654364105, %ecx
  subq %rcx, %r13
  jmp inst_rev_was_n__let_z
  retq
  retq
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movl $0, %eax
  retq⸩

def code_inst_rev_was_n : Program :=
  n0 ++ n1 ++ n2 ++ n3 ++ n4 ++ n5 ++ n6 ++ n7 ++ n8 ++ n9 ++ n10 ++ n11 ++ n12 ++ n16 ++ n17 ++ n20 ++ n21 ++ n21z ++ n22 ++ n23 ++ n24 ++ n25 ++
  n27 ++ n28 ++ n30 ++ n31 ++ n32 ++ n33 ++ n33z ++ n34 ++ n35 ++ n36 ++ n37

end ConLecheX86.F2.Prove.Walk.WnWasCode
