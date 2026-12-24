# @function pa_natval

        .text
        .globl  pa_natval
        .type   pa_natval, @function
pa_natval:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        movq    1040(%r14), %r10
        cmpl    $0, (%r10,%rdi,4)
        jne     cl_reject
        pushq   %rdi
        testq   %rdx, %rdx
        je      cl_reject
        cmpq    $19, %rdx
        ja      pa_natval__big
        xorl    %eax, %eax
        xorl    %ecx, %ecx
pa_natval__loop:
        cmpq    %rdx, %rcx
        jae     pa_natval__small
        movzbl  (%rsi,%rcx), %r8d
        subl    $48, %r8d
        cmpl    $9, %r8d
        ja      cl_reject
        imulq   $10, %rax, %rax
        addq    %r8, %rax
        addq    $1, %rcx
        jmp     pa_natval__loop
pa_natval__small:
        movq    %rax, %rdi
        callq   st_mk_natlit
        jmp     pa_natval__bind
pa_natval__big:
        xorl    %ecx, %ecx
pa_natval__chk:
        cmpq    %rdx, %rcx
        jae     pa_natval__dec
        movzbl  (%rsi,%rcx), %r8d
        subl    $48, %r8d
        cmpl    $9, %r8d
        ja      cl_reject
        addq    $1, %rcx
        jmp     pa_natval__chk
pa_natval__dec:
        movq    %rsi, %rdi
        movq    %rdx, %rsi
        callq   nat_from_dec
pa_natval__bind:
        popq    %rcx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_natval__xmask1
        movl    $0, -536868800(%rdx,%rcx,4)
pa_natval__xmask1:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
    retq
        .size   pa_natval, .-pa_natval
