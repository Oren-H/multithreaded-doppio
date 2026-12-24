import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.Head.Ask

/-- `wm_run__ask:` (15 instructions). -/
def q0 : Program := ⸨prog|
wm_run__ask:
  cmpb $0, 1240(%r14)
  jne wm_run__asked
  cmpq $0, 536(%r14)
  jne wm_run__asked
  movq 32(%rbp), %rdx
  subq %r13, %rdx
  je wm_run__asked
  cmpq $56, %rdx
  ja wm_run__asked
  movq 104(%rbp), %rsi
  cmpq $1, %rsi
  je wm_run__asked
  movl %ebx, %ecx
  movabsq $11400714819323198485, %r11
  movq %rdx, %r8⸩

/-- `wm_run__ask_h:` (8 instructions). -/
def qh : Program := ⸨prog|
wm_run__ask_h:
  movl -4(%r13,%r8), %edi
  testl %edi, %edi
  jne wm_run__ask_n
  movl 4092(%r13,%r8), %r9d
  movl 8(%rbp,%r9), %edi
  testl %edi, %edi
  je wm_run__asked
  movl %edi, -4(%r13,%r8)⸩

/-- `wm_run__ask_n:` (22 instructions). -/
def qn : Program := ⸨prog|
wm_run__ask_n:
  testl $1024, (%r15,%rdi,4)
  jne wm_run__asked
  addq %rdi, %rcx
  imulq %r11, %rcx
  subq $4, %r8
  jne wm_run__ask_h
  movq %rcx, %rdi
  shrq $24, %rdi
  movzwl %di, %edi
  movl $4096, %r10d
  subq 48(%rbp), %r10
  imulq %r10, %rdi
  cmpq $2097152, %rdi
  ja wm_run__asked
  shrq $39, %rcx
  andq $33554368, %rcx
  addq 3688(%r14), %rcx
  movl 120(%rbp), %r10d
  testq %rsi, %rsi
  je wm_run__ask_e
  movl 4(%rbp,%rsi), %r10d
  movl 12(%r15,%r10,4), %r10d⸩

/-- `wm_run__ask_e:` (7 instructions). -/
def qe : Program := ⸨prog|
wm_run__ask_e:
  testl %r10d, %r10d
  je wm_run__asked
  testl $1024, (%r15,%r10,4)
  jne wm_run__asked
  cmpl %ebx, (%rcx)
  jne wm_run__ask_new
  movq %rdx, %r8⸩

/-- `wm_run__ask_c:` (9 instructions). -/
def qc : Program := ⸨prog|
wm_run__ask_c:
  movl -4(%r13,%r8), %edi
  cmpl %edi, 4(%rcx,%r8)
  jne wm_run__ask_new
  subq $4, %r8
  jne wm_run__ask_c
  cmpq $56, %rdx
  je wm_run__ask_same
  cmpl $0, 8(%rcx,%rdx)
  jne wm_run__ask_new⸩

/-- `wm_run__ask_same:` (17 instructions). -/
def qs : Program := ⸨prog|
wm_run__ask_same:
  movl 4(%rcx), %edi
  cmpl %r10d, %edi
  je wm_run__asked
  pushq %rax
  pushq %r10
  pushq %rcx
  subq $8, %rsp
  movl $0, %esi
  callq asks_get
  addq $8, %rsp
  popq %rcx
  popq %r10
  testl %eax, %eax
  jne wm_run__ask_hit
  popq %rax
  movl %r10d, 4(%rcx)
  jmp wm_run__asked⸩

/-- `wm_run__ask_hit:` (4 instructions). -/
def qi : Program := ⸨prog|
wm_run__ask_hit:
  addq $8, %rsp
  movl %eax, %ebx
  movq 32(%rbp), %r13
  jmp wm_run__stop_t⸩

/-- `wm_run__ask_new:` (3 instructions). -/
def qw : Program := ⸨prog|
wm_run__ask_new:
  movl %ebx, (%rcx)
  movl %r10d, 4(%rcx)
  movq %rdx, %r8⸩

/-- `wm_run__ask_w:` (8 instructions). -/
def qx : Program := ⸨prog|
wm_run__ask_w:
  movl -4(%r13,%r8), %edi
  movl %edi, 4(%rcx,%r8)
  subq $4, %r8
  jne wm_run__ask_w
  cmpq $56, %rdx
  je wm_run__asked
  movl $0, 8(%rcx,%rdx)
  jmp wm_run__asked⸩

/-- The question, in the order of the text. -/
def code : Program := q0 ++ qh ++ qn ++ qe ++ qc ++ qs ++ qi ++ qw ++ qx

end ConLecheX86.F2.Prove.Head.Ask
