# @function rn_ind

        .text
        .globl  rn_ind
        .type   rn_ind, @function
rn_ind:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %r12
        movq    16(%r12), %rbx
        movq    24(%r12), %rbp
rn_ind__ty:
        testq   %rbp, %rbp
        je      rn_ind__ct0
        movq    8(%rbx), %rdi
        movq    16(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        movq    24(%rbx), %rdi
        movq    32(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        movq    64(%rbx), %rdi
        movq    72(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        leaq    80(%rbx), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
        leaq    112(%rbx), %rdi
        movl    $1, %esi
        movl    $3, %edx
        callq   rn_ids
        addq    $160, %rbx
        subq    $1, %rbp
        jmp     rn_ind__ty
rn_ind__ct0:
        movq    32(%r12), %rbx
        movq    40(%r12), %rbp
rn_ind__ct:
        testq   %rbp, %rbp
        je      rn_ind__rc0
        testb   $2, 0(%rbx)
        je      rn_ind__ctl
        leaq    16(%rbx), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
rn_ind__ctl:
        movq    32(%rbx), %rdi
        movq    40(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        leaq    48(%rbx), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
        leaq    72(%rbx), %rdi
        movl    $1, %esi
        movl    $3, %edx
        callq   rn_ids
        addq    $80, %rbx
        subq    $1, %rbp
        jmp     rn_ind__ct
rn_ind__rc0:
        movq    48(%r12), %rbx
        movq    56(%r12), %rbp
rn_ind__rc:
        testq   %rbp, %rbp
        je      rn_ind__done
        movq    8(%rbx), %rdi
        movq    16(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        movq    40(%rbx), %rdi
        movq    48(%rbx), %rsi
        movl    $1, %edx
        callq   rn_ids
        leaq    56(%rbx), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
        leaq    112(%rbx), %rdi
        movl    $1, %esi
        movl    $3, %edx
        callq   rn_ids
        movq    96(%rbx), %r12
        movq    104(%rbx), %r13
rn_ind__ru:
        testq   %r13, %r13
        je      rn_ind__rcn
        leaq    8(%r12), %rdi
        movl    $1, %esi
        movl    $1, %edx
        callq   rn_ids
        leaq    24(%r12), %rdi
        movl    $1, %esi
        movl    $3, %edx
        callq   rn_ids
        addq    $32, %r12
        subq    $1, %r13
        jmp     rn_ind__ru
rn_ind__rcn:
        addq    $120, %rbx
        subq    $1, %rbp
        jmp     rn_ind__rc
rn_ind__done:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   rn_ind, .-rn_ind
