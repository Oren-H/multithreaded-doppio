# @function pa_lam

        .text
        .globl  pa_lam
        .type   pa_lam, @function
pa_lam:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rcx
        jae     cl_exhausted
        cmpq    %rax, %r8
        jae     cl_exhausted
        movq    1040(%r14), %rdx
        movl    (%rdx,%rcx,4), %edi
        movl    (%rdx,%r8,4), %esi
        subq    $8, %rsp
        callq   st_mk_lam
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_lam, .-pa_lam
