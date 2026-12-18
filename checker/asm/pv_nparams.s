# @function pv_nparams

        .text
        .globl  pv_nparams
        .type   pv_nparams, @function
pv_nparams:
        xorl    %eax, %eax
        testq   %rsi, %rsi
        je      pv_nparams__ret
        movq    104(%rdi), %rax
pv_nparams__loop:
        testq   %rsi, %rsi
        je      pv_nparams__ret
        cmpq    104(%rdi), %rax
        jne     cl_decline
        addq    $160, %rdi
        subq    $1, %rsi
        jmp     pv_nparams__loop
pv_nparams__ret:
        retq
        .size   pv_nparams, .-pv_nparams
