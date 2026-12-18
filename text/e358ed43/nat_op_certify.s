# @function nat_op_certify

        .text
        .globl  nat_op_certify
        .type   nat_op_certify, @function
nat_op_certify:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $72, %rsp
        movl    %edi, %ebx
        callq   nat_op_guard
        testl   %eax, %eax
        je      cl_decline
        movl    12(%rdx), %r12d
        addq    %r14, %r12
        movl    (%r12), %r13d
        cmpl    $7, %r13d
        ja      cl_exhausted
        shlq    $5, %rbx
        addq    1080(%r14), %rbx
        xorl    %ebp, %ebp
nat_op_certify__subst:
        cmpl    %r13d, %ebp
        jae     nat_op_certify__certs
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    4(%r12,%rbp,8), %edx
        callq   subst_const0
        movl    %eax, (%rsp,%rbp,8)
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    8(%r12,%rbp,8), %edx
        callq   subst_const0
        movl    %eax, 4(%rsp,%rbp,8)
        addl    $1, %ebp
        jmp     nat_op_certify__subst
nat_op_certify__certs:
        xorl    %ebp, %ebp
nat_op_certify__cert:
        cmpl    %r13d, %ebp
        jae     nat_op_certify__done
        movl    (%rsp,%rbp,8), %edi
        movl    4(%rsp,%rbp,8), %esi
        movl    $2, %edx
        callq   defeq
        testl   %eax, %eax
        je      cl_decline
        addl    $1, %ebp
        jmp     nat_op_certify__cert
nat_op_certify__done:
        addq    $72, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   nat_op_certify, .-nat_op_certify
