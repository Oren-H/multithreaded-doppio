# @function pa_app

        .text
        .globl  pa_app
        .type   pa_app, @function
pa_app:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1040(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    4048(%r14), %rsi
        jae     pa_app__xmask1
        movl    -536868800(%r10,%rsi,4), %r9d
pa_app__xmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r10,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        cmpq    %rax, %rdx
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    4048(%r14), %rdx
        jae     pa_app__xmask2
        movl    -536868800(%r10,%rdx,4), %r9d
pa_app__xmask2:
        orl     %r9d, 4032(%r14)
        movl    (%r10,%rdx,4), %esi
        testl   %esi, %esi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_app
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_app__xmask3
        movl    4032(%r14), %r8d
        movl    %r8d, -536868800(%rdx,%rcx,4)
pa_app__xmask3:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
        .size   pa_app, .-pa_app
