# @function pi_validate

        .text
        .globl  pi_validate
        .type   pi_validate, @function
pi_validate:
        pushq   %rbx
        pushq   %rbp
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    16(%rbx), %rdi
        movq    24(%rbx), %rsi
        callq   pv_unsafe
        movq    16(%rbx), %rdi
        movq    24(%rbx), %rsi
        callq   pv_flags
        movq    16(%rbx), %rdi
        movq    24(%rbx), %rsi
        callq   pv_nparams
        movq    %rax, %rbp
        movq    16(%rbx), %rdi
        movq    24(%rbx), %rsi
        movl    $160, %edx
        movq    %rbx, %rcx
        callq   pv_alls
        movq    48(%rbx), %rdi
        movq    56(%rbx), %rsi
        movl    $120, %edx
        movq    %rbx, %rcx
        callq   pv_alls
        movq    %rbx, %rdi
        callq   pv_flat
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        callq   pv_ctors
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        callq   pv_recs
        movq    %rbp, %rax
        addq    $8, %rsp
        popq    %rbp
        popq    %rbx
        retq
        .size   pi_validate, .-pi_validate
