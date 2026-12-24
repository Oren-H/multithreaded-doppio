# @function ps_pick
        .text
        .globl  ps_pick
        .type   ps_pick, @function
ps_pick:
        cmpq    $0, 4048(%r14)
        jne     ps_lines
        jmp     ps_plain
        retq
        retq
        retq
        retq
        retq
        retq
        retq
        .size   ps_pick, .-ps_pick
