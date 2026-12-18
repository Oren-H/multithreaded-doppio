# @function pn_init

        .text
        .globl  pn_init
        .type   pn_init, @function
pn_init:
        movq    %rdi, 1416(%r14)
        movq    %rsi, 1424(%r14)
        movq    $0, 848(%r14)
        movq    $0, 856(%r14)
        retq
        .size   pn_init, .-pn_init
