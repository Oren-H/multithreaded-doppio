# @function pa_gap

        .text
        .globl  pa_gap
        .type   pa_gap, @function
pa_gap:
        movl    $1, 3696(%r14)
        retq
        .size   pa_gap, .-pa_gap
