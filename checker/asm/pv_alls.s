# @function pv_alls

        .text
        .globl  pv_alls
        .type   pv_alls, @function
pv_alls:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
pv_alls__loop:
        testq   %rbp, %rbp
        je      pv_alls__ret
        leaq    8(%rbx), %rax
        movq    (%rax), %rdi
        movq    8(%rax), %rsi
        movq    16(%r13), %rdx
        movq    24(%r13), %rcx
        callq   pv_names_eq
        testl   %eax, %eax
        je      cl_reject
        addq    %r12, %rbx
        subq    $1, %rbp
        jmp     pv_alls__loop
pv_alls__ret:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pv_alls, .-pv_alls
