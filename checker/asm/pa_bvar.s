# @function pa_bvar

        .text
        .globl  pa_bvar
        .type   pa_bvar, @function
pa_bvar:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1040(%r14), %r10
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        movq    %rsi, %rdi
        callq   st_mk_bvar
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_bvar__xmask1
        movl    $0, -536868800(%rdx,%rcx,4)
pa_bvar__xmask1:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
    retq
        .size   pa_bvar, .-pa_bvar
