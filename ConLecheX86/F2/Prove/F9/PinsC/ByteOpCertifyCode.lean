import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify

/-- `byte_op_certify:` (15 instructions). -/
def b_entry : Program := ⸨prog|
byte_op_certify:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movl %edi, %ebx
  movl %esi, %r12d
  cmpl $2, %r12d
  je byte_op_certify__ofnat
  callq byte_arr_ok
  testl %eax, %eax
  je cl_decline
  testl %r12d, %r12d
  je byte_op_certify__stored
  jmp byte_op_certify__tower⸩

/-- `byte_op_certify__ofnat:` (11 instructions). -/
def b_ofnat : Program := ⸨prog|
byte_op_certify__ofnat:
  callq nat_lit_ok
  testl %eax, %eax
  je cl_decline
  movl 8584(%r14), %edi
  callq lit_name_ok
  testl %eax, %eax
  je cl_decline
  movl 8332(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline⸩

/-- `byte_op_certify__tower:` (11 instructions). -/
def b_tower : Program := ⸨prog|
byte_op_certify__tower:
  movl 14996(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  movl 15000(%r14), %edi
  callq env_find
  testq %rax, %rax
  je cl_decline
  callq byte_tower_ok
  testl %eax, %eax
  je cl_decline⸩

/-- `byte_op_certify__stored:` (17 instructions). -/
def b_stored : Program := ⸨prog|
byte_op_certify__stored:
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  movl 12(%rbx), %eax
  shlq $3, %rax
  addq 1112(%r14), %rax
  cmpl $0, (%rax)
  jne cl_decline
  movl 14988(%r14), %eax
  movl $14784, %r13d
  testl %r12d, %r12d
  je byte_op_certify__type
  movl 14992(%r14), %eax
  movl $14848, %r13d
  cmpl $1, %r12d
  je byte_op_certify__type
  movl 14984(%r14), %eax
  movl $14912, %r13d⸩

/-- `byte_op_certify__type:` (8 instructions). -/
def b_type : Program := ⸨prog|
byte_op_certify__type:
  cmpl 16(%rbx), %eax
  jne cl_decline
  movl %r13d, %r12d
  addq %r14, %r12
  movl (%r12), %r13d
  cmpl $7, %r13d
  ja cl_exhausted
  xorl %ebp, %ebp⸩

/-- `byte_op_certify__subst:` (14 instructions). -/
def b_subst : Program := ⸨prog|
byte_op_certify__subst:
  cmpl %r13d, %ebp
  jae byte_op_certify__certs
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 4(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, (%rsp,%rbp,8)
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 8(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, 4(%rsp,%rbp,8)
  addl $1, %ebp
  jmp byte_op_certify__subst⸩

/-- `byte_op_certify__certs:` (1 instructions). -/
def b_certs : Program := ⸨prog|
byte_op_certify__certs:
  xorl %ebp, %ebp⸩

/-- `byte_op_certify__cert:` (10 instructions). -/
def b_cert : Program := ⸨prog|
byte_op_certify__cert:
  cmpl %r13d, %ebp
  jae byte_op_certify__done
  movl (%rsp,%rbp,8), %edi
  movl 4(%rsp,%rbp,8), %esi
  movl $3, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  addl $1, %ebp
  jmp byte_op_certify__cert⸩

/-- `byte_op_certify__done:` (6 instructions). -/
def b_done : Program := ⸨prog|
byte_op_certify__done:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b_entry ++ b_ofnat ++ b_tower ++ b_stored ++ b_type ++ b_subst ++ b_certs ++ b_cert ++ b_done

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
