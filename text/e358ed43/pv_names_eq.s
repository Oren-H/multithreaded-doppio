# @function pv_names_eq

        .text
        .globl  pv_names_eq
        .type   pv_names_eq, @function
pv_names_eq:
        xorl    %eax, %eax
        cmpq    %rcx, %rsi
        jne     pv_names_eq__ret
        xorl    %r8d, %r8d
pv_names_eq__loop:
        cmpq    %rsi, %r8
        jae     pv_names_eq__yes
        movq    (%rdi,%r8,8), %r9
        cmpq    80(%rdx), %r9
        jne     pv_names_eq__ret
        addq    $160, %rdx
        addq    $1, %r8
        jmp     pv_names_eq__loop
pv_names_eq__yes:
        movl    $1, %eax
pv_names_eq__ret:
        retq
        .size   pv_names_eq, .-pv_names_eq
