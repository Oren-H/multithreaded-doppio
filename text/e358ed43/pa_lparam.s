# @function pa_lparam

        .text
        .globl  pa_lparam
        .type   pa_lparam, @function
pa_lparam:
        movq    1056(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    1048(%r14), %rsi
        jae     cl_exhausted
        movq    1024(%r14), %rdx
        movl    (%rdx,%rsi,4), %edi
        subq    $8, %rsp
        callq   st_mk_lparam
        addq    $8, %rsp
        movq    1056(%r14), %rcx
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1056(%r14)
        retq
        .size   pa_lparam, .-pa_lparam
