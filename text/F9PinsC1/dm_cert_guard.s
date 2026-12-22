# @function dm_cert_guard

        .text
        .globl  dm_cert_guard
        .type   dm_cert_guard, @function
dm_cert_guard:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rsi, %rbx
        callq   pin_term_guard
        testl   %eax, %eax
        je      dm_cert_guard__no
        xorl    %r12d, %r12d
dm_cert_guard__loop:
        cmpl    (%rbx), %r12d
        jae     dm_cert_guard__eq
        movl    4(%rbx,%r12,4), %edi
        callq   consts_resolve
        testl   %eax, %eax
        je      dm_cert_guard__no
        addl    $1, %r12d
        jmp     dm_cert_guard__loop
dm_cert_guard__eq:
        movl    12(%rbx), %edi
        callq   consts_resolve
        jmp     dm_cert_guard__out
dm_cert_guard__no:
        xorl    %eax, %eax
dm_cert_guard__out:
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   dm_cert_guard, .-dm_cert_guard
