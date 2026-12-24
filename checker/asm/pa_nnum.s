# @function pa_nnum

        .text
        .globl  pa_nnum
        .type   pa_nnum, @function
pa_nnum:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rdi
        movq    1024(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    (%r10,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        movq    %rdx, %rsi
        callq   st_mk_nnum
        popq    %rcx
        movq    1024(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1048(%r14), %rcx
        jne     pa_gap
        addq    $1, 1048(%r14)
        retq
        .size   pa_nnum, .-pa_nnum
