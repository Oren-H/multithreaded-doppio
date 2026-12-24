# @function pa_proj

        .text
        .globl  pa_proj
        .type   pa_proj, @function
pa_proj:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        movq    %rdx, %r8
        shrq    $32, %r8
        jne     cl_decline
        pushq   %rdi
        movq    1040(%r14), %r10
        movq    1024(%r14), %r11
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    (%r11,%rsi,4), %edi
        testl   %edi, %edi
        je      cl_reject
        movq    %rdx, %rsi
        cmpq    %rax, %rcx
        jae     cl_reject
        movl    $-2147483648, %r9d
        cmpq    4048(%r14), %rcx
        jae     pa_proj__xmask1
        movl    -536868800(%r10,%rcx,4), %r9d
pa_proj__xmask1:
        movl    %r9d, 4032(%r14)
        movl    (%r10,%rcx,4), %edx
        testl   %edx, %edx
        je      cl_reject
        movq    (%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        callq   st_mk_proj
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_proj__xmask2
        movl    4032(%r14), %r8d
        movl    %r8d, -536868800(%rdx,%rcx,4)
pa_proj__xmask2:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
        .size   pa_proj, .-pa_proj
