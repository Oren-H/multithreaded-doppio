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
        movq    1072(%r14), %r8
        movq    1024(%r14), %r9
        xorl    %ecx, %ecx
        movl    %ecx, 4040(%r14)
pa_lps__loop:
        cmpq    %rsi, %rcx
        jae     pa_lps__done
        movq    (%rdi,%rcx,8), %r10
        cmpq    %r8, %r10
        jae     cl_reject
        movl    (%r9,%r10,4), %r10d
        testl   %r10d, %r10d
        je      cl_reject
        movl    %r10d, 4(%rdx,%rcx,4)
        imull   $-1640531535, %r10d, %r11d
        shrl    $24, %r11d
pa_lps__look:
        cmpl    %r10d, 3133440(%r14,%r11,8)
        je      pa_lps__found
        cmpl    $0, 3133440(%r14,%r11,8)
        je      pa_lps__next
        addl    $1, %r11d
        andl    $255, %r11d
        jmp     pa_lps__look
pa_lps__found:
        movl    3133444(%r14,%r11,8), %r11d
        orl     %r11d, 4040(%r14)
pa_lps__next:
        addq    $1, %rcx
        jmp     pa_lps__loop
pa_lps__done:
        retq
        .size   pa_lps, .-pa_lps
