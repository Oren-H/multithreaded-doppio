# @function pa_const

        .text
        .globl  pa_const
        .type   pa_const, @function
pa_const:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    1048(%r14), %rsi
        jae     cl_exhausted
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    1024(%r14), %rax
        movl    (%rax,%rsi,4), %ebx
        movq    %rdx, %rbp
        movq    %rcx, %r12
        movq    1056(%r14), %r8
        movq    1032(%r14), %r9
        xorl    %ecx, %ecx
pa_const__loop:
        cmpq    %r12, %rcx
        jae     pa_const__done
        movq    (%rbp,%rcx,8), %rax
        cmpq    %r8, %rax
        jae     pa_const__undef
        movl    (%r9,%rax,4), %eax
        movl    %eax, (%rbp,%rcx,4)
        addq    $1, %rcx
        jmp     pa_const__loop
pa_const__done:
        movq    %rbp, %rdi
        movq    %r12, %rsi
        callq   st_mk_llist
        movl    %ebx, %edi
        movl    %eax, %esi
        callq   st_mk_const
        popq    %r12
        popq    %rbp
        popq    %rbx
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
pa_const__undef:
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     cl_exhausted
        .size   pa_const, .-pa_const
