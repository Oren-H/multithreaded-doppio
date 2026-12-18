# @function pa_proj

        .text
        .globl  pa_proj
        .type   pa_proj, @function
pa_proj:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        movq    %rdx, %r8
        shrq    $32, %r8
        jne     cl_decline
        cmpq    1048(%r14), %rsi
        jae     cl_exhausted
        cmpq    %rax, %rcx
        jae     cl_exhausted
        movq    1024(%r14), %r8
        movl    (%r8,%rsi,4), %edi
        movq    %rdx, %rsi
        movq    1040(%r14), %r8
        movl    (%r8,%rcx,4), %edx
        subq    $8, %rsp
        callq   st_mk_proj
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_proj, .-pa_proj
