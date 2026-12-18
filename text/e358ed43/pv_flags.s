# @function pv_flags

        .text
        .globl  pv_flags
        .type   pv_flags, @function
pv_flags:
        testq   %rsi, %rsi
        je      pv_flags__ret
        movq    0(%rdi), %rcx
        andl    $63488, %ecx
pv_flags__loop:
        testq   %rsi, %rsi
        je      pv_flags__end
        movq    0(%rdi), %rax
        andl    $63488, %eax
        cmpl    %ecx, %eax
        jne     cl_reject
        addq    $160, %rdi
        subq    $1, %rsi
        jmp     pv_flags__loop
pv_flags__end:
        testl   %ecx, %ecx
        je      pv_flags__ret
        cmpl    $63488, %ecx
        jne     cl_reject
pv_flags__ret:
        retq
        .size   pv_flags, .-pv_flags
