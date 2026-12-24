# @function pa_lam

        .text
        .globl  pa_lam
        .type   pa_lam, @function
pa_lam:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1040(%r14), %r10
        cmpq    %rax, %rcx
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    4048(%r14), %rcx
        jae     pa_lam__xmask1
        movl    -536868800(%r10,%rcx,4), %r9d
pa_lam__xmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r10,%rcx,4), %edi
        testl   %edi, %edi
        je      cl_reject
        cmpq    %rax, %r8
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    4048(%r14), %r8
        jae     pa_lam__xmask2
        movl    -536868800(%r10,%r8,4), %r9d
pa_lam__xmask2:
        orl     %r9d, 4032(%r14)
        movl    (%r10,%r8,4), %esi
        testl   %esi, %esi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_lam
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_lam__xmask3
        movl    4032(%r14), %r8d
        movl    %r8d, -536868800(%rdx,%rcx,4)
pa_lam__xmask3:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
        .size   pa_lam, .-pa_lam
