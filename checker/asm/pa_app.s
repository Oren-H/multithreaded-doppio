# @function pa_app

        .text
        .globl  pa_app
        .type   pa_app, @function
pa_app:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rsi
        jae     cl_exhausted
        cmpq    %rax, %rdx
        jae     cl_exhausted
        movq    1040(%r14), %rcx
        movl    (%rcx,%rsi,4), %edi
        movl    (%rcx,%rdx,4), %esi
        subq    $8, %rsp
        callq   st_mk_app
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_app, .-pa_app
