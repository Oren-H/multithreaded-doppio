# @function lps_has

        .text
        .globl  lps_has
        .type   lps_has, @function
lps_has:
        xorl    %ecx, %ecx
lps_has__loop:
        cmpq    %rsi, %rcx
        jae     lps_has__no
        cmpl    (%rdi,%rcx,4), %edx
        je      lps_has__yes
        addq    $1, %rcx
        jmp     lps_has__loop
lps_has__yes:
        movl    $1, %eax
        retq
lps_has__no:
        xorl    %eax, %eax
        retq
        .size   lps_has, .-lps_has
