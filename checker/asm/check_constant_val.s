# @function check_constant_val
.text
.globl check_constant_val
.type check_constant_val, @function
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
    je cl_reject
check_constant_val__red:
    cmpl 8420(%r14), %ebx
    je check_constant_val__red1
    cmpl 8424(%r14), %ebx
    jne check_constant_val__sorry
check_constant_val__red1:
    testl $2, %r13d
    je cl_reject
check_constant_val__sorry:
    cmpl 8288(%r14), %ebx
    jne check_constant_val__lit
    testl $4, %r13d
    je cl_reject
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
    jne check_constant_val__range
check_constant_val__fv:
    testl $256, %eax
    jne cl_reject
    testl $8, %r13d
    jne check_constant_val__names
    movq %rbp, %rdi
    movl %r12d, %esi
    callq names_first
    cmpl $1, %eax
    je check_constant_val__names
    jb cl_reject
    movq %rbp, %rdi
    movl %r12d, %esi
    callq names_consts
    testl %eax, %eax
    jne check_constant_val__both
    movq %rbp, %rdi
    movl %r12d, %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_reject
check_constant_val__names:
    movl %r12d, %edi
    callq cv_resolve
check_constant_val__both:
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
    retq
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
    jmp check_constant_val__fv
.size check_constant_val, .-check_constant_val
