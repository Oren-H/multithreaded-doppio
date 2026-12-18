# @function lps_eq

        .text
        .globl  lps_eq
        .type   lps_eq, @function
lps_eq:
        cmpq    %rcx, %rsi
        jne     lps_eq__no
        xorl    %ecx, %ecx
lps_eq__loop:
        cmpq    %rsi, %rcx
        jae     lps_eq__yes
        movl    (%rdi,%rcx,4), %eax
        cmpl    (%rdx,%rcx,4), %eax
        jne     lps_eq__no
        addq    $1, %rcx
        jmp     lps_eq__loop
lps_eq__yes:
        movl    $1, %eax
        retq
lps_eq__no:
        xorl    %eax, %eax
        retq
        .size   lps_eq, .-lps_eq
