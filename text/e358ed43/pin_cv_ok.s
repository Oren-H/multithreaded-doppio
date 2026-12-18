# @function pin_cv_ok pin_crec_ok

        .text
        .globl  pin_cv_ok
        .type   pin_cv_ok, @function
pin_cv_ok:
        cmpl    4(%rcx), %edi
        jne     pin_cv_ok__no
        cmpl    8(%rcx), %edx
        jne     pin_cv_ok__no
        movl    (%rsi), %eax
        movl    12(%rcx), %r8d
        leaq    4(%rsi), %rdi
        movq    %rax, %rsi
        leaq    16(%rcx), %rdx
        movq    %r8, %rcx
        jmp     lps_eq
pin_cv_ok__no:
        xorl    %eax, %eax
        retq
        .size   pin_cv_ok, .-pin_cv_ok

        .globl  pin_crec_ok
        .type   pin_crec_ok, @function
pin_crec_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rsi, %rbx
        movq    %rdx, %rbp
        movq    %rcx, %r12
        callq   env_find
        testq   %rax, %rax
        je      pin_crec_ok__no
        movzbl  0(%rax), %ecx
        cmpl    %ebp, %ecx
        jne     pin_crec_ok__no
        cmpl    $5, %ebp
        je      pin_crec_ok__c3
        cmpl    $6, %ebp
        jne     pin_crec_ok__cv
pin_crec_ok__c3:
        cmpq    24(%rax), %r12
        jne     pin_crec_ok__no
pin_crec_ok__cv:
        movl    8(%rax), %edi
        movl    12(%rax), %esi
        leaq    (%rdx,%rsi,8), %rsi
        movl    16(%rax), %edx
        movq    %rbx, %rcx
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     pin_cv_ok
pin_crec_ok__no:
        xorl    %eax, %eax
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pin_crec_ok, .-pin_crec_ok
