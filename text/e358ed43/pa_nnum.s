# @function pa_nnum

        .text
        .globl  pa_nnum
        .type   pa_nnum, @function
pa_nnum:
        movq    1048(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rsi
        jae     cl_exhausted
        movq    1024(%r14), %rax
        movl    (%rax,%rsi,4), %edi
        movq    %rdx, %rsi
        subq    $8, %rsp
        callq   st_mk_nnum
        addq    $8, %rsp
        movq    1048(%r14), %rcx
        movq    1024(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1048(%r14)
        retq
        .size   pa_nnum, .-pa_nnum
