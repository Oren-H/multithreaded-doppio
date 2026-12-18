# @function nat_shape

        .text
        .globl  nat_shape
        .type   nat_shape, @function
nat_shape:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movl    %esi, %ebx
        movl    %edx, %r12d
        movl    %ecx, %r13d
        callq   env_find
        testq   %rax, %rax
        je      nat_shape__no
        testl   %ebx, %ebx
        je      nat_shape__kind_ok
        movzbl  0(%rax), %ecx
        cmpl    %ebx, %ecx
        jne     nat_shape__no
nat_shape__kind_ok:
        cmpl    16(%rax), %r12d
        jne     nat_shape__no
        testl   %r13d, %r13d
        je      nat_shape__yes
        movl    12(%rax), %ecx
        shlq    $3, %rcx
        addq    %rdx, %rcx
        cmpl    $0, (%rcx)
        jne     nat_shape__no
nat_shape__yes:
        movl    $1, %eax
        jmp     nat_shape__out
nat_shape__no:
        xorl    %eax, %eax
nat_shape__out:
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   nat_shape, .-nat_shape
