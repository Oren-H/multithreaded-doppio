# @function pa_byteval

        .text
        .globl  pa_byteval
        .type   pa_byteval, @function
pa_byteval:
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
        callq   st_mk_bytelit
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_byteval, .-pa_byteval
