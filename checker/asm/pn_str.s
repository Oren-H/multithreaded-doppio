# @function pn_str

        .text
        .globl  pn_str
        .type   pn_str, @function
pn_str:
        cmpb    $34, (%rdi)
        jne     cl_exhausted
        pushq   %rbx
        leaq    1(%rdi), %rbx
        movq    %rbx, %rdi
        leaq    864(%r14), %rsi
        callq   ps_str
        cmpq    %rbx, 864(%r14)
        jne     cl_exhausted
        popq    %rbx
        retq
        .size   pn_str, .-pn_str
