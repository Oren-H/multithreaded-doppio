# @function quot_form_ok

        .text
        .globl  quot_form_ok
        .type   quot_form_ok, @function
quot_form_ok:
        cmpq    $4, %rdi
        ja      cl_exhausted
        je      quot_form_ok__sound
        movl    $1, %eax
        retq
quot_form_ok__sound:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rsi, %rbx
        movq    %rdx, %rbp
        movq    %rcx, %r12
        xorl    %r13d, %r13d
        movl    8236(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      quot_form_ok__b
        leaq    10752(%r14), %r8
        movl    8(%rax), %ecx
        cmpl    4(%r8), %ecx
        jne     quot_form_ok__b
        movl    12(%rax), %ecx
        leaq    (%rdx,%rcx,8), %rcx
        movl    (%rcx), %edx
        movl    12(%r8), %esi
        cmpq    %rsi, %rdx
        cmovbq  %rdx, %rsi
        movq    %rsi, (%rsp)
        leaq    16(%r8), %rdx
        movq    %rdx, 8(%rsp)
        leaq    4(%rcx), %rdx
        movq    %rdx, 16(%rsp)
        movl    16(%rax), %edi
        movl    8(%r8), %esi
        movq    %rsp, %rdx
        callq   pin_eqe
        movl    %eax, %r13d
quot_form_ok__b:
        movl    $4, %edi
        movq    %rbx, %rsi
        movq    %rbp, %rdx
        movq    %r12, %rcx
        callq   quot_lifted
        xorl    %ecx, %ecx
        cmpl    %r13d, %eax
        sete    %cl
        movl    %ecx, %eax
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   quot_form_ok, .-quot_form_ok
