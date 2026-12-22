# @function sg_subst sg_cert_guard sg_cert_check

        .text
        .globl  sg_subst
        .type   sg_subst, @function
sg_subst:
        testl   %edi, %edi
        jne     subst_const0
        movl    %edx, %eax
        retq
        .size   sg_subst, .-sg_subst

        .globl  sg_cert_guard
        .type   sg_cert_guard, @function
sg_cert_guard:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rsi, %rbx
        movl    %edx, %ebp
        movl    %ecx, %r13d
        callq   pin_term_guard
        testl   %eax, %eax
        je      sg_cert_guard__no
        xorl    %r12d, %r12d
sg_cert_guard__ty:
        cmpl    0(%rbx), %r12d
        jae     sg_cert_guard__concl
        movl    %ebp, %edi
        movl    %r13d, %esi
        movl    16(%rbx,%r12,4), %edx
        callq   sg_subst
        movl    %eax, %edi
        callq   consts_resolve
        testl   %eax, %eax
        je      sg_cert_guard__no
        addl    $1, %r12d
        jmp     sg_cert_guard__ty
sg_cert_guard__concl:
        movl    %ebp, %edi
        movl    %r13d, %esi
        movl    8(%rbx), %edx
        callq   sg_subst
        movl    %eax, %edi
        callq   consts_resolve
        jmp     sg_cert_guard__out
sg_cert_guard__no:
        xorl    %eax, %eax
sg_cert_guard__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   sg_cert_guard, .-sg_cert_guard

        .globl  sg_cert_check
        .type   sg_cert_check, @function
sg_cert_check:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rsi, %rbx
        movl    %edx, %ebp
        movl    %ecx, %r13d
        movl    %edi, (%rsp)
        xorl    %r12d, %r12d
sg_cert_check__app:
        cmpl    0(%rbx), %r12d
        jae     sg_cert_check__infer
        movl    %ebp, %edi
        movl    %r13d, %esi
        movl    16(%rbx,%r12,4), %edx
        callq   sg_subst
        movl    %r12d, %edi
        movl    %eax, %esi
        callq   st_mk_fvar
        movl    (%rsp), %edi
        movl    %eax, %esi
        callq   st_mk_app
        movl    %eax, (%rsp)
        addl    $1, %r12d
        jmp     sg_cert_check__app
sg_cert_check__infer:
        movl    (%rsp), %edi
        xorl    %esi, %esi
        movl    4(%rbx), %edx
        callq   infer
        movl    %eax, (%rsp)
        movl    %ebp, %edi
        movl    %r13d, %esi
        movl    8(%rbx), %edx
        callq   sg_subst
        movl    (%rsp), %edi
        movl    %eax, %esi
        movl    4(%rbx), %edx
        callq   defeq
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   sg_cert_check, .-sg_cert_check
