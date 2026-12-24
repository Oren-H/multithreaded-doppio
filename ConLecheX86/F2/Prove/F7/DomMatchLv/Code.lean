import Kraken.X64.Parser
import X86WP.Core
import AsmRead

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F7.DomMatchLv.Code

set_option maxRecDepth 8192

/-- `lvl_match` (2 instructions). -/
def l_entry : Program := ⸨prog|
lvl_match:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `lvl_match__top` (12 instructions). -/
def l_top : Program := ⸨prog|
lvl_match__top:
  movl 0(%r15,%rdi,4), %eax
  cmpb $20, %al
  je lvl_match__param
  testl $512, %eax
  je lvl_match__same
  cmpb %al, 0(%r15,%rsi,4)
  jne lvl_match__no
  cmpb $17, %al
  jne lvl_match__bin
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp lvl_match__top⸩

/-- `lvl_match__bin` (14 instructions). -/
def l_bin : Program := ⸨prog|
lvl_match__bin:
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  callq lvl_match
  addq $8, %rsp
  popq %rsi
  popq %rdi
  testl %eax, %eax
  je lvl_match__no
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  jmp lvl_match__top⸩

/-- `lvl_match__param` (3 instructions). -/
def l_param : Program := ⸨prog|
lvl_match__param:
  movl 8(%r15,%rdi,4), %eax
  movl -4(%rbx), %r8d
  xorl %ecx, %ecx⸩

/-- `lvl_match__look` (6 instructions). -/
def l_look : Program := ⸨prog|
lvl_match__look:
  cmpl (%rbx,%rcx,4), %eax
  je lvl_match__found
  addq $1, %rcx
  cmpq %r8, %rcx
  jb lvl_match__look
  jmp lvl_match__same⸩

/-- `lvl_match__found` (1 instructions). -/
def l_found : Program := ⸨prog|
lvl_match__found:
  movl (%r12,%rcx,4), %edi⸩

/-- `lvl_match__same` (4 instructions). -/
def l_same : Program := ⸨prog|
lvl_match__same:
  xorl %eax, %eax
  cmpl %esi, %edi
  sete %al
  retq⸩

/-- `lvl_match__no` (2 instructions). -/
def l_no : Program := ⸨prog|
lvl_match__no:
  xorl %eax, %eax
  retq⸩

/-- `dom_match_lv` (2 instructions). -/
def d_entry : Program := ⸨prog|
dom_match_lv:
  cmpq 56(%r14), %rsp
  jb cl_exhausted⸩

/-- `dom_match_lv__top` (15 instructions). -/
def d_top : Program := ⸨prog|
dom_match_lv__top:
  movl 0(%r15,%rdi,4), %eax
  testl $512, %eax
  je dom_match_go
  cmpb %al, 0(%r15,%rsi,4)
  jne dom_match_lv__no
  cmpb $5, %al
  je dom_match_lv__app
  cmpb $4, %al
  je dom_match_lv__const
  cmpb $7, %al
  je dom_match_lv__bin
  cmpb $6, %al
  je dom_match_lv__bin
  cmpb $3, %al
  je dom_match_lv__sort⸩

/-- `dom_match_lv__no` (2 instructions). -/
def d_no : Program := ⸨prog|
dom_match_lv__no:
  xorl %eax, %eax
  retq⸩

/-- `dom_match_lv__sort` (3 instructions). -/
def d_sort : Program := ⸨prog|
dom_match_lv__sort:
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp lvl_match⸩

/-- `dom_match_lv__const` (10 instructions). -/
def d_const : Program := ⸨prog|
dom_match_lv__const:
  movl 8(%r15,%rdi,4), %eax
  cmpl %eax, 8(%r15,%rsi,4)
  jne dom_match_lv__no
  movl 12(%r15,%rdi,4), %edi
  movl 12(%r15,%rsi,4), %esi
  movq 8(%r15,%rdi,4), %r9
  cmpq 8(%r15,%rsi,4), %r9
  jne dom_match_lv__no
  leaq 16(%r15,%rdi,4), %rdi
  leaq 16(%r15,%rsi,4), %rsi⸩

/-- `dom_match_lv__lvl` (6 instructions). -/
def d_lvl : Program := ⸨prog|
dom_match_lv__lvl:
  movl (%rdi), %eax
  movl (%rsi), %ecx
  cmpb $20, 0(%r15,%rax,4)
  jne dom_match_lv__deep
  movl 8(%r15,%rax,4), %eax
  xorl %r8d, %r8d⸩

/-- `dom_match_lv__look` (8 instructions). -/
def d_look : Program := ⸨prog|
dom_match_lv__look:
  cmpl (%rbx,%r8,4), %eax
  je dom_match_lv__found
  addq $1, %r8
  cmpl -4(%rbx), %r8d
  jb dom_match_lv__look
  cmpl %ecx, (%rdi)
  jne dom_match_lv__no
  jmp dom_match_lv__next⸩

/-- `dom_match_lv__found` (2 instructions). -/
def d_found : Program := ⸨prog|
dom_match_lv__found:
  cmpl %ecx, (%r12,%r8,4)
  jne dom_match_lv__no⸩

/-- `dom_match_lv__next` (6 instructions). -/
def d_next : Program := ⸨prog|
dom_match_lv__next:
  addq $4, %rdi
  addq $4, %rsi
  subq $1, %r9
  jne dom_match_lv__lvl
  movl $1, %eax
  retq⸩

/-- `dom_match_lv__deep` (12 instructions). -/
def d_deep : Program := ⸨prog|
dom_match_lv__deep:
  pushq %rdi
  pushq %rsi
  pushq %r9
  movl %eax, %edi
  movl %ecx, %esi
  callq lvl_match
  popq %r9
  popq %rsi
  popq %rdi
  testl %eax, %eax
  jne dom_match_lv__next
  retq⸩

/-- `dom_match_lv__app` (12 instructions). -/
def d_app : Program := ⸨prog|
dom_match_lv__app:
  movl 8(%r15,%rdi,4), %ecx
  movl 8(%r15,%rsi,4), %r8d
  testl $512, 0(%r15,%rcx,4)
  jne dom_match_lv__call
  cmpw %dx, 2(%r15,%rcx,4)
  jbe dom_match_lv__cut
  cmpb $1, 0(%r15,%rcx,4)
  jne dom_match_lv__call
  movq 8(%r15,%rcx,4), %rax
  subq %rdx, %rax
  negq %rax
  movl -4(%r10,%rax,4), %ecx⸩

/-- `dom_match_lv__cut` (2 instructions). -/
def d_cut : Program := ⸨prog|
dom_match_lv__cut:
  cmpl %r8d, %ecx
  jne dom_match_lv__no⸩

/-- `dom_match_lv__f` (3 instructions). -/
def d_f : Program := ⸨prog|
dom_match_lv__f:
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  jmp dom_match_lv__top⸩

/-- `dom_match_lv__call` (12 instructions). -/
def d_call : Program := ⸨prog|
dom_match_lv__call:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl %ecx, %edi
  movl %r8d, %esi
  callq dom_match_lv
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  jne dom_match_lv__f
  retq⸩

/-- `dom_match_lv__bin` (17 instructions). -/
def d_bin : Program := ⸨prog|
dom_match_lv__bin:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  movl 4(%r15,%rdi,4), %edi
  movl 4(%r15,%rsi,4), %esi
  callq dom_match_lv
  popq %rdx
  popq %rsi
  popq %rdi
  testl %eax, %eax
  je dom_match_lv__no
  addq $1, %rdx
  cmpq $65535, %rdx
  jae dom_match_lv__no
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  jmp dom_match_lv__top⸩

/-- `lvl_match`. -/
def codeL : Program := l_entry ++ l_top ++ l_bin ++ l_param ++ l_look ++ l_found ++ l_same ++ l_no

/-- `dom_match_lv`. -/
def codeM : Program := d_entry ++ d_top ++ d_no ++ d_sort ++ d_const ++ d_lvl ++ d_look ++ d_found ++ d_next ++ d_deep ++ d_app ++ d_cut ++ d_f ++ d_call ++ d_bin

end ConLecheX86.F2.Prove.F7.DomMatchLv.Code
