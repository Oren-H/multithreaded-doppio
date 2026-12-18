# @function pa_limax

        .text
        .globl  pa_limax
        .type   pa_limax, @function
pa_limax:
        movq    1056(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rsi
        jae     cl_exhausted
        cmpq    %rax, %rdx
        jae     cl_exhausted
        movq    1032(%r14), %rcx
        movl    (%rcx,%rsi,4), %edi
        movl    (%rcx,%rdx,4), %esi
        subq    $8, %rsp
        callq   st_mk_limax
        addq    $8, %rsp
        movq    1056(%r14), %rcx
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1056(%r14)
        retq
        .size   pa_limax, .-pa_limax
