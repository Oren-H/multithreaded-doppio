# @function pa_sort

        .text
        .globl  pa_sort
        .type   pa_sort, @function
pa_sort:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1040(%r14), %r10
        movq    1032(%r14), %r11
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    $131072, %rsi
        jae     pa_sort__lmask1
        movl    57741376(%r14,%rsi,4), %r9d
pa_sort__lmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r11,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_sort
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_sort__xmask2
        movl    4032(%r14), %r8d
        movl    %r8d, -536868800(%rdx,%rcx,4)
pa_sort__xmask2:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
        .size   pa_sort, .-pa_sort
