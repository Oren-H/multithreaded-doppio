# @function pg_ind

        .text
        .globl  pg_ind
        .type   pg_ind, @function
pg_ind:
        pushq   %rbx
        callq   ps_skip_ws
        movq    %rdx, %rbx
        movq    776(%r14), %rax
        movq    792(%r14), %rcx
        subq    %rax, %rcx
        cmpq    $80, %rcx
        jb      cl_exhausted
        leaq    80(%rax), %rcx
        movq    %rcx, 784(%r14)
        movq    800(%r14), %rcx
        movq    %rcx, 808(%r14)
        movq    752(%r14), %rcx
        movq    %rcx, 760(%r14)
        movq    %rbx, %rdi
        movl    $5, %esi
        movq    %rax, %rdx
        callq   pi_obj
        movq    776(%r14), %rax
        leaq    1280(%r14), %rsi
        movq    $22, 0(%rsi)
        movq    $0, 8(%rsi)
        movq    64(%rax), %rcx
        movq    %rcx, 16(%rsi)
        movq    72(%rax), %rcx
        movq    %rcx, 24(%rsi)
        movq    24(%rax), %rcx
        movq    %rcx, 32(%rsi)
        movq    32(%rax), %rcx
        movq    %rcx, 40(%rsi)
        movq    48(%rax), %rcx
        movq    %rcx, 48(%rsi)
        movq    56(%rax), %rcx
        movq    %rcx, 56(%rsi)
        popq    %rbx
        retq
        .size   pg_ind, .-pg_ind
