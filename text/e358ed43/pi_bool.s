# @function pi_bool

        .text
        .globl  pi_bool
        .type   pi_bool, @function
pi_bool:
        movl    (%rdi), %eax
        cmpl    $0x65757274, %eax
        je      pi_bool__true
        cmpl    $0x736c6166, %eax
        jne     cl_exhausted
        cmpb    $101, 4(%rdi)
        jne     cl_exhausted
        leaq    5(%rdi), %rdx
        xorl    %eax, %eax
        retq
pi_bool__true:
        leaq    4(%rdi), %rdx
        movl    $1, %eax
        retq
        .size   pi_bool, .-pi_bool
