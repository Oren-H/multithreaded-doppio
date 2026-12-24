# @function pn_variant
        .text
        .globl  pn_variant
        .type   pn_variant, @function
pn_variant:
        movq    848(%r14), %rax
        cmpq    %rax, %rdi
        jae     pn_variant__new
        shlq    $11, %rdi
        movq    840(%r14), %rax
        leaq    0(%rax,%rdi), %rax
        retq
pn_variant__new:
        jne     pn_variant__none
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %r13
        movq    856(%r14), %rbx
        movq    1424(%r14), %rcx
        subq    %rbx, %rcx
        jb      pn_variant__end
        cmpq    $8, %rcx
        jb      pn_variant__end
        subq    $8, %rcx
        movq    1416(%r14), %rsi
        movq    (%rsi,%rbx), %rbp
        cmpq    %rcx, %rbp
        ja      pn_variant__end
        cmpq    $8, %r13
        jae     cl_exhausted
        cmpq    $4194288, %rbp
        ja      cl_exhausted
        leaq    8(%rsi,%rbx), %rsi
        movq    840(%r14), %rdi
        addq    $2097152, %rdi
        movq    %rbp, %rcx
        andq    $-32, %rcx
        xorl    %edx, %edx
        testq   %rcx, %rcx
        je      pn_variant__tail
pn_variant__q:
        movq    (%rsi,%rdx), %r8
        movq    8(%rsi,%rdx), %r9
        movq    %r8, (%rdi,%rdx)
        movq    %r9, 8(%rdi,%rdx)
        movq    16(%rsi,%rdx), %r8
        movq    24(%rsi,%rdx), %r9
        movq    %r8, 16(%rdi,%rdx)
        movq    %r9, 24(%rdi,%rdx)
        addq    $32, %rdx
        cmpq    %rcx, %rdx
        jne     pn_variant__q
pn_variant__tail:
        cmpq    %rbp, %rdx
        je      pn_variant__copied
pn_variant__b:
        movzbl  (%rsi,%rdx), %r8d
        movb    %r8b, (%rdi,%rdx)
        addq    $1, %rdx
        cmpq    %rbp, %rdx
        jne     pn_variant__b
pn_variant__copied:
        movb    $10, (%rdi,%rbp)
        movq    %r13, %rax
        shlq    $11, %rax
        movq    840(%r14), %r12
        leaq    0(%r12,%rax), %r12
        movq    %rdi, %rsi
        leaq    (%rdi,%rbp), %rdx
        movq    %r12, %rdi
        callq   pn_dump
        leaq    1(%r13), %rax
        movq    %rax, 848(%r14)
        leaq    8(%rbx,%rbp), %rax
        movq    %rax, 856(%r14)
        movq    %r12, %rax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
pn_variant__end:
        xorl    %eax, %eax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
pn_variant__none:
        xorl    %eax, %eax
        retq
        .size   pn_variant, .-pn_variant
