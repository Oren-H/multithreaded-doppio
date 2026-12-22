# @function pa_push

        .text
        .globl  pa_push
        .type   pa_push, @function
pa_push:
        movq    1088(%r14), %rax
        cmpq    1096(%r14), %rax
        jae     cl_exhausted
        movq    %rax, %r8
        shlq    $5, %r8
        addq    1080(%r14), %r8
        movq    %rdi, (%r8)
        movq    %rsi, 8(%r8)
        movq    %rdx, 16(%r8)
        movq    %rcx, 24(%r8)
        leaq    1(%rax), %r9
        movq    %r9, 1088(%r14)
        retq
        .size   pa_push, .-pa_push
