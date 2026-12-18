# @function pv_unsafe

        .text
        .globl  pv_unsafe
        .type   pv_unsafe, @function
pv_unsafe:
pv_unsafe__loop:
        testq   %rsi, %rsi
        je      pv_unsafe__ret
        cmpq    $0, 56(%rdi)
        jne     cl_decline
        addq    $160, %rdi
        subq    $1, %rsi
        jmp     pv_unsafe__loop
pv_unsafe__ret:
        retq
        .size   pv_unsafe, .-pv_unsafe
