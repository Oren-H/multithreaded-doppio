# @function pv_flat

        .text
        .globl  pv_flat
        .type   pv_flat, @function
pv_flat:
        movq    16(%rdi), %r8
        movq    24(%rdi), %r9
        movq    40(%rdi), %r10
        movq    824(%r14), %r11
        xorl    %ecx, %ecx
        xorl    %edx, %edx
pv_flat__type:
        cmpq    %r9, %rcx
        jae     pv_flat__count
        leaq    24(%r8), %rax
        movq    (%rax), %rsi
        movq    8(%rax), %rdi
pv_flat__ctor:
        testq   %rdi, %rdi
        je      pv_flat__next
        cmpq    %r10, %rdx
        jae     cl_reject
        movq    832(%r14), %rax
        subq    %r11, %rax
        cmpq    $16, %rax
        jb      cl_exhausted
        movq    (%rsi), %rax
        movq    %rax, 0(%r11)
        movq    %rcx, 8(%r11)
        addq    $16, %r11
        addq    $1, %rdx
        addq    $8, %rsi
        subq    $1, %rdi
        jmp     pv_flat__ctor
pv_flat__next:
        addq    $160, %r8
        addq    $1, %rcx
        jmp     pv_flat__type
pv_flat__count:
        cmpq    %r10, %rdx
        jne     cl_reject
        movq    824(%r14), %rsi
pv_flat__outer:
        cmpq    %r11, %rsi
        je      pv_flat__ret
        movq    0(%rsi), %rax
        leaq    16(%rsi), %rdi
pv_flat__inner:
        cmpq    %r11, %rdi
        je      pv_flat__onext
        cmpq    0(%rdi), %rax
        je      cl_reject
        addq    $16, %rdi
        jmp     pv_flat__inner
pv_flat__onext:
        addq    $16, %rsi
        jmp     pv_flat__outer
pv_flat__ret:
        retq
        .size   pv_flat, .-pv_flat
