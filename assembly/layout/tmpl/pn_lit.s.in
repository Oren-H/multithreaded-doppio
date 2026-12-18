# @function pn_lit

        .text
        .globl  pn_lit
        .type   pn_lit, @function
pn_lit:
        movq    %rsi, %rax
        subq    %rdi, %rax
        cmpq    %rcx, %rax
        jb      cl_exhausted
        xorl    %r8d, %r8d
        jmp     pn_lit__test
pn_lit__loop:
        movzbl  (%rdi,%r8), %r9d
        cmpb    (%rdx,%r8), %r9b
        jne     cl_exhausted
        addq    $1, %r8
pn_lit__test:
        cmpq    %rcx, %r8
        jb      pn_lit__loop
        leaq    (%rdi,%rcx), %rax
        retq
        .size   pn_lit, .-pn_lit
