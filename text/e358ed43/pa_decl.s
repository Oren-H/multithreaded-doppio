# @function pa_decl

        .text
        .globl  pa_decl
        .type   pa_decl, @function
pa_decl:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    16(%rbx), %rax
        cmpq    1048(%r14), %rax
        jae     cl_exhausted
        movq    1024(%r14), %rcx
        movl    (%rcx,%rax,4), %r12d
        movq    24(%rbx), %rdi
        movq    32(%rbx), %rsi
        callq   pa_lps
        movq    %rax, %r13
        movq    40(%rbx), %rax
        cmpq    1064(%r14), %rax
        jae     cl_exhausted
        movq    1040(%r14), %rcx
        movl    (%rcx,%rax,4), %ebp
        movq    0(%rbx), %rax
        cmpq    $19, %rax
        je      pa_decl__thm
        cmpq    $18, %rax
        je      pa_decl__def
        cmpq    $17, %rax
        je      pa_decl__ax
        cmpq    $20, %rax
        je      pa_decl__opq
        cmpq    $21, %rax
        je      pa_decl__quot
        jmp     cl_exhausted
pa_decl__thm:
        movq    48(%rbx), %rax
        cmpq    1064(%r14), %rax
        jae     cl_exhausted
        movq    1040(%r14), %rcx
        movl    (%rcx,%rax,4), %edx
        shlq    $32, %rdx
        orq     %rbp, %rdx
        movl    $3, %edi
        xorl    %ecx, %ecx
        jmp     pa_decl__push
pa_decl__def:
        cmpq    $4, 80(%rbx)
        jne     cl_decline
        movq    72(%rbx), %rax
        cmpl    $1701208435, (%rax)
        jne     cl_decline
        movq    48(%rbx), %rax
        cmpq    1064(%r14), %rax
        jae     cl_exhausted
        movq    1040(%r14), %rcx
        movl    (%rcx,%rax,4), %edx
        shlq    $32, %rdx
        orq     %rbp, %rdx
        movq    56(%rbx), %rax
        xorl    %ecx, %ecx
        cmpq    $2, %rax
        jne     pa_decl__defw0
        movq    64(%rbx), %rcx
pa_decl__defw0:
        shlq    $8, %rax
        orq     $2, %rax
        movq    %rax, %rdi
        jmp     pa_decl__push
pa_decl__ax:
        cmpq    $0, 48(%rbx)
        jne     cl_decline
        movl    $1, %edi
        movq    %rbp, %rdx
        xorl    %ecx, %ecx
        jmp     pa_decl__push
pa_decl__opq:
        cmpq    $0, 56(%rbx)
        jne     cl_decline
        movq    48(%rbx), %rax
        cmpq    1064(%r14), %rax
        jae     cl_exhausted
        movq    1040(%r14), %rcx
        movl    (%rcx,%rax,4), %edx
        shlq    $32, %rdx
        orq     %rbp, %rdx
        movl    $4, %edi
        xorl    %ecx, %ecx
        jmp     pa_decl__push
pa_decl__quot:
        movq    48(%rbx), %rcx
        movq    56(%rbx), %rax
        cmpq    $4, %rax
        je      pa_decl__q4
        cmpq    $3, %rax
        jne     cl_exhausted
        movzwl  (%rcx), %eax
        cmpl    $28265, %eax
        jne     cl_exhausted
        cmpb    $100, 2(%rcx)
        jne     cl_exhausted
        movl    $3, %eax
        jmp     pa_decl__q
pa_decl__q4:
        movl    (%rcx), %ecx
        xorl    %eax, %eax
        cmpl    $1701869940, %ecx
        je      pa_decl__q
        movl    $1, %eax
        cmpl    $1919906915, %ecx
        je      pa_decl__q
        movl    $2, %eax
        cmpl    $1952868716, %ecx
        jne     cl_exhausted
pa_decl__q:
        shlq    $8, %rax
        orq     $5, %rax
        movq    %rax, %rdi
        movq    %rbp, %rdx
        xorl    %ecx, %ecx
pa_decl__push:
        movq    %r13, %rsi
        shlq    $32, %rsi
        orq     %r12, %rsi
        callq   pa_push
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pa_decl, .-pa_decl
