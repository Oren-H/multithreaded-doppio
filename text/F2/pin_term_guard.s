# @function pin_term_guard

        .text
        .globl  pin_term_guard
        .type   pin_term_guard, @function
pin_term_guard:
        movl    (%r15,%rdi,4), %eax
        movl    %eax, %ecx
        andl    $4294901760, %ecx
        cmpl    $4294901760, %ecx
        je      cl_exhausted
        testl   %ecx, %ecx
        jne     pin_term_guard__no
        testl   $256, %eax
        jne     pin_term_guard__no
        testl   $512, %eax
        jne     pin_term_guard__no
        jmp     consts_resolve
pin_term_guard__no:
        xorl    %eax, %eax
        retq
        .size   pin_term_guard, .-pin_term_guard
