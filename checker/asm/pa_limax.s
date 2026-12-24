# @function pa_limax

        .text
        .globl  pa_limax
        .type   pa_limax, @function
pa_limax:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1032(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    $131072, %rsi
        jae     pa_limax__lmask1
        movl    57741376(%r14,%rsi,4), %r9d
pa_limax__lmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r10,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        cmpq    %rax, %rdx
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    $131072, %rdx
        jae     pa_limax__lmask2
        movl    57741376(%r14,%rdx,4), %r9d
pa_limax__lmask2:
        orl     %r9d, 4032(%r14)
        movl    (%r10,%rdx,4), %esi
        testl   %esi, %esi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_limax
        popq    %rcx
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        cmpq    $131072, %rcx
        jae     pa_limax__nomask
        movl    4032(%r14), %r8d
        movl    %r8d, 57741376(%r14,%rcx,4)
pa_limax__nomask:
        cmpq    1056(%r14), %rcx
        jne     pa_gap
        addq    $1, 1056(%r14)
        retq
        .size   pa_limax, .-pa_limax
