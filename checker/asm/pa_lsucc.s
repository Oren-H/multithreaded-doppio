# @function pa_lsucc

        .text
        .globl  pa_lsucc
        .type   pa_lsucc, @function
pa_lsucc:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1032(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    $131072, %rsi
        jae     pa_lsucc__lmask1
        movl    57741376(%r14,%rsi,4), %r9d
pa_lsucc__lmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r10,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_lsucc
        popq    %rcx
        movq    1032(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        cmpq    $131072, %rcx
        jae     pa_lsucc__nomask
        movl    4032(%r14), %r8d
        movl    %r8d, 57741376(%r14,%rcx,4)
pa_lsucc__nomask:
        cmpq    1056(%r14), %rcx
        jne     pa_gap
        addq    $1, 1056(%r14)
        retq
        .size   pa_lsucc, .-pa_lsucc
