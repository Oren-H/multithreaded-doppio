# @function pa_lps

        .text
        .globl  pa_lps
        .type   pa_lps, @function
pa_lps:
        movq    %rsi, %rax
        shrq    $32, %rax
        jne     cl_decline
        movq    1120(%r14), %rax
        leaq    2(%rsi), %rcx
        shrq    %rcx
        addq    %rax, %rcx
        cmpq    1128(%r14), %rcx
        ja      cl_exhausted
        movq    %rcx, 1120(%r14)
        movq    1112(%r14), %rdx
        leaq    (%rdx,%rax,8), %rdx
        movl    %esi, (%rdx)
        movq    1048(%r14), %r8
        movq    1024(%r14), %r9
        xorl    %ecx, %ecx
pa_lps__loop:
        cmpq    %rsi, %rcx
        jae     pa_lps__done
        movq    (%rdi,%rcx,8), %r10
        cmpq    %r8, %r10
        jae     cl_exhausted
        movl    (%r9,%r10,4), %r10d
        movl    %r10d, 4(%rdx,%rcx,4)
        addq    $1, %rcx
        jmp     pa_lps__loop
pa_lps__done:
        retq
        .size   pa_lps, .-pa_lps
