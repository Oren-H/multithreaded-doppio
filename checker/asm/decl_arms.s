# @function value_check prop_check check_defn_val check_thm_val check_opaque_val check_axiom check_quot quot_arm
.text
.globl value_check
.type value_check, @function
value_check:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %rcx
    subq $8, %rsp
    movq %rdi, %rbx
    movl %esi, %ebp
    movl %edx, %r12d
    movl 0(%r15,%r12,4), %eax
    testl $4294901760, %eax
    jne value_check__range
value_check__fv:
    testl $256, %eax
    jne cl_reject
    testl $8, 8(%rsp)
    jne value_check__names
    movq %rbx, %rdi
    movl %r12d, %esi
    callq names_first
    cmpl $1, %eax
    je value_check__names
    jb cl_reject
    movq %rbx, %rdi
    movl %r12d, %esi
    callq names_consts
    testl %eax, %eax
    jne value_check__both
    movq %rbx, %rdi
    movl %r12d, %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_reject
value_check__names:
    movl %r12d, %edi
    callq cv_resolve
value_check__both:
    movl %r12d, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    cmpb $6, 0(%r15,%r12,4)
    jne value_check__inf
    movl %ebp, %esi
    shlq $32, %rsi
    callq infer_body
    jmp value_check__cmp
value_check__inf:
    callq infer
value_check__cmp:
    movl %eax, %edi
    movl %ebp, %esi
    xorl %edx, %edx
    callq defeq
    testl %eax, %eax
    je cl_reject
    addq $16, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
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
    jmp value_check__fv
.size value_check, .-value_check
.globl prop_check
.type prop_check, @function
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
    jmp cl_decline
prop_check__ok:
    popq %rbx
    retq
.size prop_check, .-prop_check
.globl check_defn_val
.type check_defn_val, @function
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
    shrq $32, %rdi
    movl %edi, %esi
    movq %r13, %rdi
    movl 16(%rbx), %edx
    movl 20(%rbx), %ecx
    movq 0(%rbx), %r8
    shrq $62, %r8
    callq names_pass
    movq %rax, 0(%rsp)
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    leal 1(%rax), %ecx
    callq check_constant_val
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    movq 0(%rsp), %rcx
    callq value_check
    movzbl 20(%r15,%r12,4), %eax
    andl $31, %eax
    cmpl $8, %eax
    jb check_defn_val__install
    cmpl $15, %eax
    jae check_defn_val__divmod
    movl %ebp, %edi
    callq nat_op_certify
    jmp check_defn_val__install
check_defn_val__divmod:
    cmpl $23, %eax
    jae check_defn_val__byteop
    movl %ebp, %edi
    callq div_mod_pin
    jmp check_defn_val__install
check_defn_val__byteop:
    subl $23, %eax
    cmpl $3, %eax
    jae check_defn_val__oflist
    movl %eax, %esi
    movl %ebp, %edi
    callq byte_op_certify
    jmp check_defn_val__install
check_defn_val__oflist:
    movl %ebp, %edi
    callq of_list_gate
check_defn_val__install:
    movq %rbx, %rdi
    callq env_install_defn
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size check_defn_val, .-check_defn_val
.globl check_thm_val
.type check_thm_val, @function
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
    shrq $32, %rdi
    movl %edi, %esi
    movq %r13, %rdi
    movl 16(%rbx), %edx
    movl 20(%rbx), %ecx
    movq 0(%rbx), %r8
    shrq $62, %r8
    callq names_pass
    movq %rax, 0(%rsp)
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    movl %eax, %ecx
    callq check_constant_val
    movl 16(%rbx), %edi
    callq prop_check
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    movq 0(%rsp), %rcx
    callq value_check
    movq %rbx, %rdi
    callq env_install_thm
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size check_thm_val, .-check_thm_val
.globl check_opaque_val
.type check_opaque_val, @function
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
    shrq $32, %rdi
    movl %edi, %esi
    movq %r13, %rdi
    movl 16(%rbx), %edx
    movl 20(%rbx), %ecx
    movq 0(%rbx), %r8
    shrq $62, %r8
    callq names_pass
    movq %rax, 0(%rsp)
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    leal 2(%rax), %ecx
    callq check_constant_val
    movq %r13, %rdi
    movl 16(%rbx), %esi
    movl 20(%rbx), %edx
    movq 0(%rsp), %rcx
    callq value_check
    cmpl 8420(%r14), %r12d
    je check_opaque_val__pin
    cmpl 8424(%r14), %r12d
    jne check_opaque_val__install
check_opaque_val__pin:
    movl %ebp, %edi
    callq reduce_pin
check_opaque_val__install:
    movq %rbx, %rdi
    callq env_install_opaque
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size check_opaque_val, .-check_opaque_val
.globl check_axiom
.type check_axiom, @function
check_axiom:
    movl %edi, %esi
    movq %rsi, %rax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movl 8(%rax), %eax
    cmpl 8252(%r14), %eax
    jne check_axiom__ccv
    movl $4, %edi
    jmp quot_arm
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
    jmp check_axiom__install
check_axiom__ofred:
    cmpl 8428(%r14), %r12d
    je check_axiom__ofred1
    cmpl 8432(%r14), %r12d
    jne check_axiom__rest
check_axiom__ofred1:
    movl %r12d, %edi
    movq %r13, %rsi
    movl 16(%rbx), %edx
    callq of_reduce_ax_ok
    testl %eax, %eax
    je cl_decline
    jmp check_axiom__install
check_axiom__rest:
    cmpl 8376(%r14), %r12d
    je cl_decline
    cmpl 8380(%r14), %r12d
    je cl_decline
    cmpl 8288(%r14), %r12d
    jne cl_decline
    jmp check_axiom__ret
check_axiom__install:
    movq %rbx, %rdi
    callq env_install_axiom
check_axiom__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size check_axiom, .-check_axiom
.globl check_quot
.type check_quot, @function
check_quot:
    movl %edi, %esi
    movq %rsi, %rax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movzbl 1(%rax), %edi
    jmp quot_arm
.size check_quot, .-check_quot
.globl quot_arm
.type quot_arm, @function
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
    jmp cl_reject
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
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
.size quot_arm, .-quot_arm
