import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.Hand.Prove.F1.PsId

/-- `ps_id:` (31 instructions). -/
def b_entry : Program := ⸨prog|
ps_id:
  movq (%rdi), %rax
  movabsq $3472328296227680304, %rcx
  xorq %rcx, %rax
  movabsq $8536140394893047414, %rdx
  addq %rax, %rdx
  orq %rax, %rdx
  movabsq $-9187201950435737472, %rcx
  andq %rcx, %rdx
  je ps_id__rd_long
  bswapq %rdx
  bsrq %rdx, %rcx
  xorl $63, %ecx
  je ps_id__rd_nodigit
  testb %al, %al
  je ps_id__rd_zero
  movl %ecx, %edx
  shrl $3, %edx
  addq %rdi, %rdx
  negl %ecx
  shlq %cl, %rax
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax⸩

/-- `ps_id__val:` (6 instructions). -/
def b_val : Program := ⸨prog|
ps_id__val:
  cmpl $0, 3696(%r14)
  jne ps_id__gap
  movzbl %sil, %ecx
  cmpq 1040(%r14,%rcx,8), %rax
  ja ps_id__above
  retq⸩

/-- `ps_id__rd_zero:` (5 instructions). -/
def b_rd_zero : Program := ⸨prog|
ps_id__rd_zero:
  cmpl $8, %ecx
  jne cl_reject
  xorl %eax, %eax
  leaq 1(%rdi), %rdx
  jmp ps_id__val⸩

/-- `ps_id__rd_nodigit:` (9 instructions). -/
def b_rd_nodigit : Program := ⸨prog|
ps_id__rd_nodigit:
  cmpw $29, %ax
  jne cl_reject
  movzbl 2(%rdi), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe cl_reject
  xorl %eax, %eax
  leaq 2(%rdi), %rdx
  jmp ps_id__val⸩

/-- `ps_id__rd_long:` (15 instructions). -/
def b_rd_long : Program := ⸨prog|
ps_id__rd_long:
  testb %al, %al
  je cl_reject
  imulq $2561, %rax, %rax
  shrq $8, %rax
  movabsq $71777214294589695, %rcx
  andq %rcx, %rax
  imulq $6553601, %rax, %rax
  shrq $16, %rax
  movabsq $281470681808895, %rcx
  andq %rcx, %rax
  movabsq $42949672960001, %rcx
  imulq %rcx, %rax
  shrq $32, %rax
  leaq 8(%rdi), %rdx
  jmp ps_id__rd_test⸩

/-- `ps_id__rd_body:` (3 instructions). -/
def b_rd_body : Program := ⸨prog|
ps_id__rd_body:
  leaq (%rax,%rax,4), %rax
  leaq (%rcx,%rax,2), %rax
  addq $1, %rdx⸩

/-- `ps_id__rd_test:` (9 instructions). -/
def b_rd_test : Program := ⸨prog|
ps_id__rd_test:
  movzbl (%rdx), %ecx
  subl $48, %ecx
  cmpl $9, %ecx
  jbe ps_id__rd_body
  movq %rdx, %rcx
  subq %rdi, %rcx
  cmpq $19, %rcx
  ja ps_id__long
  jmp ps_id__val⸩

/-- `ps_id__gap:` (4 instructions). -/
def b_gap : Program := ⸨prog|
ps_id__gap:
  movzbl %sil, %ecx
  cmpq 3768(%r14,%rcx,8), %rax
  jae ps_id__far
  retq⸩

/-- `ps_id__above:` (2 instructions). -/
def b_above : Program := ⸨prog|
ps_id__above:
  testl $256, %esi
  jne ps_id__far⸩

/-- `ps_id__free0:` (2 instructions). -/
def b_free0 : Program := ⸨prog|
ps_id__free0:
  movq 1040(%r14,%rcx,8), %rax
  retq⸩

/-- `ps_id__long:` (8 instructions). -/
def b_long : Program := ⸨prog|
ps_id__long:
  movl %esi, %ecx
  orl $8, %ecx
  cmpl $0, 3696(%r14)
  jne ps_id__far8
  testl $256, %esi
  jne ps_id__far8
  andl $3, %ecx
  jmp ps_id__free0⸩

/-- `ps_id__far:` (1 instruction). -/
def b_far : Program := ⸨prog|
ps_id__far:
  movl %esi, %ecx⸩

/-- `ps_id__far8:` (13 instructions). -/
def b_far8 : Program := ⸨prog|
ps_id__far8:
  pushq %r8
  pushq %r9
  pushq %r10
  pushq %r11
  cmpl $0, 3696(%r14)
  jne ps_id__in
  movl $1, 3696(%r14)
  cmpq $0, 3720(%r14)
  jne ps_id__list
  pushq %rcx
  callq msk_off
  popq %rcx
  jmp ps_id__setf⸩

/-- `ps_id__list:` (3 instructions). -/
def b_list : Program := ⸨prog|
ps_id__list:
  movq 1048(%r14), %r8
  movq 1056(%r14), %r9
  movq 1064(%r14), %r10⸩

/-- `ps_id__setf:` (3 instructions). -/
def b_setf : Program := ⸨prog|
ps_id__setf:
  movq %r8, 3776(%r14)
  movq %r9, 3784(%r14)
  movq %r10, 3792(%r14)⸩

/-- `ps_id__in:` (14 instructions). -/
def b_in : Program := ⸨prog|
ps_id__in:
  movl %ecx, %r8d
  andl $3, %ecx
  testl $8, %r8d
  jne ps_id__lkey
  cmpq 3768(%r14,%rcx,8), %rax
  jb ps_id__out
  movl %ecx, %r9d
  leaq (%rax,%r9), %r10
  movq %r10, %r11
  shrq $32, %r11
  xorq %r11, %r10
  movabsq $11400714819323198485, %r11
  imulq %r11, %r10
  shrq $32, %r10⸩

/-- `ps_id__look:` (11 instructions). -/
def b_look : Program := ⸨prog|
ps_id__look:
  andq 3720(%r14), %r10
  movq %r10, %r11
  shlq $4, %r11
  addq 3736(%r14), %r11
  movq 8(%r11), %rcx
  testq %rcx, %rcx
  je ps_id__none
  cmpl %r9d, %ecx
  jne ps_id__next
  cmpq %rax, (%r11)
  je ps_id__hit⸩

/-- `ps_id__next:` (2 instructions). -/
def b_next : Program := ⸨prog|
ps_id__next:
  addq $1, %r10
  jmp ps_id__look⸩

/-- `ps_id__hit:` (2 instructions). -/
def b_hit : Program := ⸨prog|
ps_id__hit:
  shrq $32, %rcx
  movq %rcx, %rax⸩

/-- `ps_id__out:` (5 instructions). -/
def b_out : Program := ⸨prog|
ps_id__out:
  popq %r11
  popq %r10
  popq %r9
  popq %r8
  retq⸩

/-- `ps_id__none:` (16 instructions). -/
def b_none : Program := ⸨prog|
ps_id__none:
  movl %r8d, %ecx
  andl $3, %ecx
  movq 3768(%r14,%rcx,8), %r10
  addq 3792(%r14,%rcx,8), %r10
  testl $256, %r8d
  je ps_id__free
  cmpq 1072(%r14), %r10
  jae ps_id__free
  subq $1, 3728(%r14)
  jb cl_decline
  addq $1, 3792(%r14,%rcx,8)
  movq %rax, (%r11)
  movq %r10, %rcx
  shlq $32, %rcx
  orq %r9, %rcx
  movq %rcx, 8(%r11)⸩

/-- `ps_id__free:` (2 instructions). -/
def b_free : Program := ⸨prog|
ps_id__free:
  movq %r10, %rax
  jmp ps_id__out⸩

/-- `ps_id__lkey:` (7 instructions). -/
def b_lkey : Program := ⸨prog|
ps_id__lkey:
  movq %rdx, %r9
  subq %rdi, %r9
  cmpq $536870911, %r9
  ja cl_decline
  leaq 4(%rcx,%r9,8), %r9
  movq %r9, %r10
  movq %rdi, %r11⸩

/-- `ps_id__lh:` (9 instructions). -/
def b_lh : Program := ⸨prog|
ps_id__lh:
  imulq $1821285621, %r10, %r10
  movzbl (%r11), %ecx
  addq %rcx, %r10
  addq $1, %r11
  cmpq %rdx, %r11
  jne ps_id__lh
  movabsq $11400714819323198485, %r11
  imulq %r11, %r10
  shrq $32, %r10⸩

/-- `ps_id__llook:` (12 instructions). -/
def b_llook : Program := ⸨prog|
ps_id__llook:
  movq %rdi, %rax
  andq 3720(%r14), %r10
  movq %r10, %r11
  shlq $4, %r11
  addq 3736(%r14), %r11
  movq 8(%r11), %rcx
  testq %rcx, %rcx
  je ps_id__none
  cmpl %r9d, %ecx
  jne ps_id__lnext
  movq (%r11), %rcx
  pushq %r8⸩

/-- `ps_id__lc:` (10 instructions). -/
def b_lc : Program := ⸨prog|
ps_id__lc:
  movzbl (%rax), %r8d
  cmpb %r8b, (%rcx)
  jne ps_id__ldiff
  addq $1, %rax
  addq $1, %rcx
  cmpq %rdx, %rax
  jne ps_id__lc
  popq %r8
  movq 8(%r11), %rcx
  jmp ps_id__hit⸩

/-- `ps_id__ldiff:` (1 instruction). -/
def b_ldiff : Program := ⸨prog|
ps_id__ldiff:
  popq %r8⸩

/-- `ps_id__lnext:`. -/
def b_lnext : Program := ⸨prog|
ps_id__lnext:
  addq $1, %r10
  jmp ps_id__llook
  xorl %eax, %eax
  xorl %eax, %eax⸩

/-- `ps_id`: its blocks in the order of the file. -/
def code : Program := b_entry ++ b_val ++ b_rd_zero ++ b_rd_nodigit ++ b_rd_long ++ b_rd_body ++ b_rd_test ++ b_gap ++ b_above ++ b_free0 ++
  b_long ++ b_far ++ b_far8 ++ b_list ++ b_setf ++ b_in ++ b_look ++ b_next ++ b_hit ++ b_out ++ b_none ++ b_free ++ b_lkey ++ b_lh ++ b_llook ++ b_lc ++
  b_ldiff ++ b_lnext

end ConLecheX86.Hand.Prove.F1.PsId
