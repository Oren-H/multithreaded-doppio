# @function trust_compiler_ok

        .text
        .globl  trust_compiler_ok
        .type   trust_compiler_ok, @function
trust_compiler_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movl    8408(%r14), %edi
        leaq    13312(%r14), %rsi
        movl    $4, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      trust_compiler_ok__no
        movl    8412(%r14), %edi
        leaq    13440(%r14), %rsi
        movl    $5, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      trust_compiler_ok__no
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        leaq    13568(%r14), %rcx
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     pin_cv_ok
trust_compiler_ok__no:
        xorl    %eax, %eax
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   trust_compiler_ok, .-trust_compiler_ok
