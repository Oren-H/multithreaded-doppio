# @function quot_hit_at quot_lifted quot_pin_hit

        .text
        .globl  quot_hit_at
        .type   quot_hit_at, @function
quot_hit_at:
        cmpl    4(%rdi), %esi
        jne     quot_hit_at__no0
        movl    (%rdx), %eax
        cmpl    12(%rdi), %eax
        jne     quot_hit_at__no0
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %rdi, %rbx
        movq    %rdx, %rbp
        movq    %rcx, %r12
        movq    %rax, %r13
        leaq    4(%rdx), %rdi
        movq    %rax, %rsi
        callq   lps_nodup
        testl   %eax, %eax
        je      quot_hit_at__no
        movq    %r13, (%rsp)
        leaq    16(%rbx), %rax
        movq    %rax, 8(%rsp)
        leaq    4(%rbp), %rax
        movq    %rax, 16(%rsp)
        movq    %r12, %rdi
        movl    8(%rbx), %esi
        movq    %rsp, %rdx
        callq   pin_eqe
        jmp     quot_hit_at__out
quot_hit_at__no:
        xorl    %eax, %eax
quot_hit_at__out:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
quot_hit_at__no0:
        xorl    %eax, %eax
        retq
        .size   quot_hit_at, .-quot_hit_at

        .globl  quot_lifted
        .type   quot_lifted, @function
quot_lifted:
        cmpq    $4, %rdi
        ja      cl_exhausted
        testq   %rdi, %rdi
        je      quot_lifted__type
        cmpq    $4, %rdi
        je      quot_lifted__sound
        xorl    %eax, %eax
        retq
quot_lifted__type:
        leaq    10752(%r14), %rdi
        jmp     quot_hit_at
quot_lifted__sound:
        leaq    10880(%r14), %rdi
        jmp     quot_hit_at
        .size   quot_lifted, .-quot_lifted

        .globl  quot_pin_hit
        .type   quot_pin_hit, @function
quot_pin_hit:
        cmpq    $4, %rdi
        ja      cl_exhausted
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
        callq   quot_lifted
        testl   %eax, %eax
        jne     quot_pin_hit__yes
        imulq   $128, %rbx, %rax
        leaq    10112(%r14,%rax), %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movq    %r13, %rcx
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     quot_hit_at
quot_pin_hit__yes:
        movl    $1, %eax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   quot_pin_hit, .-quot_pin_hit
