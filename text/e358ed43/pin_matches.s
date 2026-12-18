# @function pin_matches

        .text
        .globl  pin_matches
        .type   pin_matches, @function
pin_matches:
        cmpl    4(%rcx), %edi
        jne     pin_matches__no
        cmpl    8(%rcx), %edx
        jne     pin_matches__no
        leaq    4(%rsi), %rdi
        movl    (%rsi), %esi
        leaq    16(%rcx), %rdx
        movl    12(%rcx), %ecx
        jmp     lps_eq
pin_matches__no:
        xorl    %eax, %eax
        retq
        .size   pin_matches, .-pin_matches
