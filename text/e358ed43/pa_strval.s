# @function pa_strval

        .text
        .globl  pa_strval
        .type   pa_strval, @function
pa_strval:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        movq    %rsi, %rdi
        movq    %rdx, %rsi
        subq    $8, %rsp
        callq   st_intern_str
        movl    %eax, %edi
        callq   st_mk_strlit
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_strval, .-pa_strval
