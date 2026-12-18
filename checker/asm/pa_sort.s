# @function pa_sort

        .text
        .globl  pa_sort
        .type   pa_sort, @function
pa_sort:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    1056(%r14), %rsi
        jae     cl_exhausted
        movq    1032(%r14), %rdx
        movl    (%rdx,%rsi,4), %edi
        subq    $8, %rsp
        callq   st_mk_sort
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_sort, .-pa_sort
