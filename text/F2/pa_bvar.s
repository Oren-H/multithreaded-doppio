# @function pa_bvar

        .text
        .globl  pa_bvar
        .type   pa_bvar, @function
pa_bvar:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        movq    %rsi, %rdi
        subq    $8, %rsp
        callq   st_mk_bvar
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_bvar, .-pa_bvar
