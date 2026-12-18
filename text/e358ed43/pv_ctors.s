# @function pv_ctors

        .text
        .globl  pv_ctors
        .type   pv_ctors, @function
pv_ctors:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rdi, %r13
        movq    %rsi, (%rsp)
        movq    16(%r13), %rbx
        movq    24(%r13), %rax
        movq    %rax, 16(%rsp)
        movq    824(%r14), %rbp
pv_ctors__type:
        cmpq    $0, 16(%rsp)
        je      pv_ctors__ret
        leaq    24(%rbx), %rax
        movq    8(%rax), %rax
        movq    %rax, 8(%rsp)
        xorl    %r12d, %r12d
pv_ctors__ctor:
        cmpq    8(%rsp), %r12
        jae     pv_ctors__next
        movq    0(%rbp), %rax
        movq    32(%r13), %rsi
        movq    40(%r13), %rdi
        xorl    %r8d, %r8d
pv_ctors__find:
        testq   %rdi, %rdi
        je      pv_ctors__found
        cmpq    48(%rsi), %rax
        jne     pv_ctors__skip
        movq    %rsi, %r8
pv_ctors__skip:
        addq    $80, %rsi
        subq    $1, %rdi
        jmp     pv_ctors__find
pv_ctors__found:
        testq   %r8, %r8
        je      cl_reject
        movq    %r8, 0(%rbp)
        movq    0(%r8), %rax
        testl   $1, %eax
        je      pv_ctors__nocidx
        cmpq    8(%r8), %r12
        jne     cl_reject
pv_ctors__nocidx:
        testl   $2, %eax
        je      pv_ctors__noinduct
        movq    80(%rbx), %rcx
        cmpq    16(%r8), %rcx
        jne     cl_reject
pv_ctors__noinduct:
        movq    72(%r8), %rdi
        callq   pv_tele
        subq    (%rsp), %rax
        jb      cl_reject
        movq    0(%rbp), %r8
        cmpq    56(%r8), %rax
        jne     cl_reject
        addq    $16, %rbp
        addq    $1, %r12
        jmp     pv_ctors__ctor
pv_ctors__next:
        addq    $160, %rbx
        subq    $1, 16(%rsp)
        jmp     pv_ctors__type
pv_ctors__ret:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pv_ctors, .-pv_ctors
