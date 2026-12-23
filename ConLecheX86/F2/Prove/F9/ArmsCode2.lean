import ConLecheX86Text.F2
import Kraken.X64.Parser
import X86WP.Policy
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F9.Arms.Code
open_if_ns ConLecheX86.Prove.F9.Arms.Code ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove

def b_value_check : Program := ⸨prog|
value_check:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl %esi, %ebp
    movl %edx, %r12d
    movl 0(%r15,%r12,4), %eax
    testl $4294901760, %eax
    jne value_check__range⸩

def b_value_check__fv : Program := ⸨prog|
value_check__fv:
    testl $256, %eax
    jne cl_reject
    movq %rbx, %rdi
    movl %r12d, %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_reject
    movl %r12d, %edi
    callq cv_resolve
    movl %r12d, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    cmpb $6, 0(%r15,%r12,4)
    jne value_check__inf
    movl %ebp, %esi
    shlq $32, %rsi
    callq infer_body
    jmp value_check__cmp⸩

def b_value_check__inf : Program := ⸨prog|
value_check__inf:
    callq infer⸩

def b_value_check__cmp : Program := ⸨prog|
value_check__cmp:
    movl %eax, %edi
    movl %ebp, %esi
    xorl %edx, %edx
    callq defeq
    testl %eax, %eax
    je cl_reject
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_value_check__range : Program := ⸨prog|
value_check__range:
    andl $4294901760, %eax
    cmpl $4294901760, %eax
    jne cl_reject
    xorl %edi, %edi
    movl $-1, %esi
    movl %r12d, %edx
    callq has_loose_bvar_in
    testl %eax, %eax
    jne cl_reject
    movl 0(%r15,%r12,4), %eax
    jmp value_check__fv⸩

def b_prop_check : Program := ⸨prog|
prop_check:
    pushq %rbx
    movl %edi, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    callq infer
    movl %eax, %edi
    xorl %esi, %esi
    callq ensure_sort
    movl %eax, %ebx
    callq st_mk_lzero
    movl %ebx, %edi
    movl %eax, %esi
    callq lvl_equiv
    cmpl $1, %eax
    je prop_check__ok
    testl %eax, %eax
    je cl_reject
    jmp cl_decline⸩

def b_prop_check__ok : Program := ⸨prog|
prop_check__ok:
    popq %rbx
    retq⸩

def b_check_defn_val : Program := ⸨prog|
check_defn_val:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebp
    movq %rbp, %rbx
    shlq $5, %rbx
    addq 1080(%r14), %rbx
    movl 8(%rbx), %r12d
    movl 12(%rbx), %r13d
    shlq $3, %r13
    addq 1112(%r14), %r13
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    movl $1, %ecx
    callq check_constant_val
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    callq value_check
    movzbl 20(%r15,%r12,4), %eax
    andl $31, %eax
    cmpl $8, %eax
    jb check_defn_val__install
    cmpl $15, %eax
    jae check_defn_val__divmod
    movl %ebp, %edi
    callq nat_op_certify
    jmp check_defn_val__install⸩

def b_check_defn_val__divmod : Program := ⸨prog|
check_defn_val__divmod:
    cmpl $23, %eax
    jae check_defn_val__byteop
    movl %ebp, %edi
    callq div_mod_pin
    jmp check_defn_val__install⸩

def b_check_defn_val__byteop : Program := ⸨prog|
check_defn_val__byteop:
    subl $23, %eax
    cmpl $3, %eax
    jae check_defn_val__oflist
    movl %eax, %esi
    movl %ebp, %edi
    callq byte_op_certify
    jmp check_defn_val__install⸩

def b_check_defn_val__oflist : Program := ⸨prog|
check_defn_val__oflist:
    movl %ebp, %edi
    callq of_list_gate⸩

def b_check_defn_val__install : Program := ⸨prog|
check_defn_val__install:
    movq %rbx, %rdi
    callq env_install_defn
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_thm_val : Program := ⸨prog|
check_thm_val:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebp
    movq %rbp, %rbx
    shlq $5, %rbx
    addq 1080(%r14), %rbx
    movl 8(%rbx), %r12d
    movl 12(%rbx), %r13d
    shlq $3, %r13
    addq 1112(%r14), %r13
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    xorl %ecx, %ecx
    callq check_constant_val
    movl 16(%rbx), %edi
    callq prop_check
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    callq value_check
    movq %rbx, %rdi
    callq env_install_thm
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_opaque_val : Program := ⸨prog|
check_opaque_val:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebp
    movq %rbp, %rbx
    shlq $5, %rbx
    addq 1080(%r14), %rbx
    movl 8(%rbx), %r12d
    movl 12(%rbx), %r13d
    shlq $3, %r13
    addq 1112(%r14), %r13
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    movl $2, %ecx
    callq check_constant_val
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    callq value_check
    cmpl 8420(%r14), %r12d
    je check_opaque_val__pin
    cmpl 8424(%r14), %r12d
    jne check_opaque_val__install⸩

def b_check_opaque_val__pin : Program := ⸨prog|
check_opaque_val__pin:
    movl %ebp, %edi
    callq reduce_pin⸩

def b_check_opaque_val__install : Program := ⸨prog|
check_opaque_val__install:
    movq %rbx, %rdi
    callq env_install_opaque
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_axiom : Program := ⸨prog|
check_axiom:
    movl %edi, %esi
    movq %rsi, %rax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movl 8(%rax), %eax
    cmpl 8252(%r14), %eax
    jne check_axiom__ccv
    movl $4, %edi
    jmp quot_arm⸩

def b_check_axiom__ccv : Program := ⸨prog|
check_axiom__ccv:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %esi, %ebp
    movq %rbp, %rbx
    shlq $5, %rbx
    addq 1080(%r14), %rbx
    movl 8(%rbx), %r12d
    movl 12(%rbx), %r13d
    shlq $3, %r13
    addq 1112(%r14), %r13
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    movl $4, %ecx
    callq check_constant_val
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    callq std_axiom_ok
    testl %eax, %eax
    jne check_axiom__install
    cmpl 8416(%r14), %r12d
    jne check_axiom__ofred
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    callq trust_compiler_ok
    testl %eax, %eax
    je cl_decline
    jmp check_axiom__install⸩

def b_check_axiom__ofred : Program := ⸨prog|
check_axiom__ofred:
    cmpl 8428(%r14), %r12d
    je check_axiom__ofred1
    cmpl 8432(%r14), %r12d
    jne check_axiom__rest⸩

def b_check_axiom__ofred1 : Program := ⸨prog|
check_axiom__ofred1:
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    callq of_reduce_ax_ok
    testl %eax, %eax
    je cl_decline
    jmp check_axiom__install⸩

def b_check_axiom__rest : Program := ⸨prog|
check_axiom__rest:
    cmpl 8376(%r14), %r12d
    je cl_decline
    cmpl 8380(%r14), %r12d
    je cl_decline
    cmpl 8288(%r14), %r12d
    jne cl_decline
    jmp check_axiom__ret⸩

def b_check_axiom__install : Program := ⸨prog|
check_axiom__install:
    movq %rbx, %rdi
    callq env_install_axiom⸩

def b_check_axiom__ret : Program := ⸨prog|
check_axiom__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_quot : Program := ⸨prog|
check_quot:
    movl %edi, %esi
    movq %rsi, %rax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movzbl 1(%rax), %edi
    jmp quot_arm⸩

def b_quot_arm : Program := ⸨prog|
quot_arm:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebp
    movl %esi, %ebx
    shlq $5, %rbx
    addq 1080(%r14), %rbx
    movl 8(%rbx), %r12d
    movl 12(%rbx), %r13d
    shlq $3, %r13
    addq 1112(%r14), %r13
    movl %ebp, %edi
    movl %r12d, %esi
    movq %r13, %rdx
    movl 16(%rbx), %ecx
    callq quot_pin_hit
    testl %eax, %eax
    jne quot_arm__preds
    cmpl $4, %ebp
    je cl_decline
    jmp cl_reject⸩

def b_quot_arm__preds : Program := ⸨prog|
quot_arm__preds:
    movl %ebp, %edi
    callq quot_preds_ok
    testl %eax, %eax
    je cl_reject
    movl %ebp, %edi
    movl %r12d, %esi
    movq %r13, %rdx
    movl 16(%rbx), %ecx
    callq quot_form_ok
    testl %eax, %eax
    je cl_reject
    movq %rbx, %rdi
    movl %ebp, %esi
    callq env_install_quot
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_constant_val : Program := ⸨prog|
check_constant_val:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movq %rsi, %rbp
    movl %edx, %r12d
    movl %ecx, %r13d
    movl %ebx, %edi
    callq env_find
    testq %rax, %rax
    jne cl_reject
    movzbl 20(%r15,%rbx,4), %eax
    andl $31, %eax
    cmpl $8, %eax
    jb check_constant_val__red
    testl $1, %r13d
    je cl_reject⸩

def b_check_constant_val__red : Program := ⸨prog|
check_constant_val__red:
    cmpl 8420(%r14), %ebx
    je check_constant_val__red1
    cmpl 8424(%r14), %ebx
    jne check_constant_val__sorry⸩

def b_check_constant_val__red1 : Program := ⸨prog|
check_constant_val__red1:
    testl $2, %r13d
    je cl_reject⸩

def b_check_constant_val__sorry : Program := ⸨prog|
check_constant_val__sorry:
    cmpl 8288(%r14), %ebx
    jne check_constant_val__lit
    testl $4, %r13d
    je cl_reject⸩

def b_check_constant_val__lit : Program := ⸨prog|
check_constant_val__lit:
    movl %ebx, %edi
    movq %rbp, %rsi
    movl %r12d, %edx
    callq lit_shape_ok
    testl %eax, %eax
    je cl_decline
    leaq 4(%rbp), %rdi
    movl (%rbp), %esi
    callq lps_nodup
    testl %eax, %eax
    je cl_reject
    movl 0(%r15,%r12,4), %eax
    testl $4294901760, %eax
    jne check_constant_val__range⸩

def b_check_constant_val__fv : Program := ⸨prog|
check_constant_val__fv:
    testl $256, %eax
    jne cl_reject
    movq %rbp, %rdi
    movl %r12d, %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_reject
    movl %r12d, %edi
    callq cv_resolve
    movl %r12d, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    callq infer
    movl %eax, %edi
    xorl %esi, %esi
    callq ensure_sort
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def b_check_constant_val__range : Program := ⸨prog|
check_constant_val__range:
    andl $4294901760, %eax
    cmpl $4294901760, %eax
    jne cl_reject
    xorl %edi, %edi
    movl $-1, %esi
    movl %r12d, %edx
    callq has_loose_bvar_in
    testl %eax, %eax
    jne cl_reject
    movl 0(%r15,%r12,4), %eax
    jmp check_constant_val__fv⸩

def declArms : Program := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds

def ccvAll : Program := b_check_constant_val ++ b_check_constant_val__red ++ b_check_constant_val__red1 ++ b_check_constant_val__sorry ++ b_check_constant_val__lit ++ b_check_constant_val__fv ++ b_check_constant_val__range

set_option maxRecDepth 100000 in
theorem ccv_eq_text : ccvAll = ConLecheX86.Text.F2.fn.check_constant_val := by rfl

/-! ## Each function's code, and where it sits in the pinned text -/

def fnValue : Program := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range

def fnProp : Program := b_prop_check ++ b_prop_check__ok

def fnDefn : Program := b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install

def fnThm : Program := b_check_thm_val

def fnOpaque : Program := b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install

def fnAxiom : Program := b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret

def fnQuot : Program := b_check_quot

def fnQuotArm : Program := b_quot_arm ++ b_quot_arm__preds

variable [X86WP.XHost]

theorem infix_mid {a b c : Program} {k : Nat} (h : X86WP.XInfixAt (a ++ (b ++ c)) k) :
    X86WP.XInfixAt b (k + a.length) :=
  h.append_right.append_left

theorem fnValue_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnValue k' := by
  refine ⟨_, infix_mid (k := k) (a := []) (c := b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnValue, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnProp_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnProp k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range) (c := b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnProp, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnDefn_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnDefn k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok) (c := b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnDefn, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnThm_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnThm k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install) (c := b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnThm, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnOpaque_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnOpaque k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val) (c := b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnOpaque, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnAxiom_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnAxiom k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install) (c := b_check_quot ++ b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnAxiom, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnQuot_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnQuot k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret) (c := b_quot_arm ++ b_quot_arm__preds) ?_⟩
  simpa only [declArms, fnQuot, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem fnQuotArm_infix {k : Nat} (hk : X86WP.XInfixAt declArms k) :
    ∃ k', X86WP.XInfixAt fnQuotArm k' := by
  refine ⟨_, infix_mid (k := k) (a := b_value_check ++ b_value_check__fv ++ b_value_check__inf ++ b_value_check__cmp ++ b_value_check__range ++ b_prop_check ++ b_prop_check__ok ++ b_check_defn_val ++ b_check_defn_val__divmod ++ b_check_defn_val__byteop ++ b_check_defn_val__oflist ++ b_check_defn_val__install ++ b_check_thm_val ++ b_check_opaque_val ++ b_check_opaque_val__pin ++ b_check_opaque_val__install ++ b_check_axiom ++ b_check_axiom__ccv ++ b_check_axiom__ofred ++ b_check_axiom__ofred1 ++ b_check_axiom__rest ++ b_check_axiom__install ++ b_check_axiom__ret ++ b_check_quot) (c := []) ?_⟩
  simpa only [declArms, fnQuotArm, List.append_assoc, List.nil_append, List.append_nil] using hk

theorem ccv_infix {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.Text.F2.fn.check_constant_val k) :
    X86WP.XInfixAt ccvAll k := by
  rw [← ccv_eq_text] at hk; exact hk

end ConLecheX86.F2.Prove.F9.Arms.Code
