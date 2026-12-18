# @function pa_let

        .text
        .globl  pa_let
        .type   pa_let, @function
pa_let:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rdx
        jae     cl_exhausted
        cmpq    %rax, %rcx
        jae     cl_exhausted
        cmpq    %rax, %r8
        jae     cl_exhausted
        movq    1040(%r14), %r9
        movl    (%r9,%rdx,4), %edi
        movl    (%r9,%rcx,4), %esi
        movl    (%r9,%r8,4), %edx
        subq    $8, %rsp
        callq   st_mk_let
        addq    $8, %rsp
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_let, .-pa_let
