# @function pa_natval

        .text
        .globl  pa_natval
        .type   pa_natval, @function
pa_natval:
        movq    1064(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        testq   %rdx, %rdx
        je      cl_exhausted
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
        ja      cl_exhausted
        imulq   $10, %rax, %rax
        addq    %r8, %rax
        addq    $1, %rcx
        jmp     pa_natval__loop
pa_natval__small:
        movq    %rax, %rdi
        subq    $8, %rsp
        callq   st_mk_natlit
        addq    $8, %rsp
        jmp     pa_natval__bind
pa_natval__big:
        xorl    %ecx, %ecx
pa_natval__chk:
        cmpq    %rdx, %rcx
        jae     pa_natval__dec
        movzbl  (%rsi,%rcx), %r8d
        subl    $48, %r8d
        cmpl    $9, %r8d
        ja      cl_exhausted
        addq    $1, %rcx
        jmp     pa_natval__chk
pa_natval__dec:
        movq    %rsi, %rdi
        movq    %rdx, %rsi
        subq    $8, %rsp
        callq   nat_from_dec
        addq    $8, %rsp
pa_natval__bind:
        movq    1064(%r14), %rcx
        movq    1040(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1064(%r14)
        retq
        .size   pa_natval, .-pa_natval
