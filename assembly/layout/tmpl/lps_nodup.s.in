# @function lps_nodup

        .text
        .globl  lps_nodup
        .type   lps_nodup, @function
lps_nodup:
        xorl    %ecx, %ecx
lps_nodup__i:
        cmpq    %rsi, %rcx
        je      lps_nodup__yes
        movl    (%rdi,%rcx,4), %eax
        leaq    1(%rcx), %rdx
lps_nodup__j:
        cmpq    %rsi, %rdx
        je      lps_nodup__inext
        cmpl    (%rdi,%rdx,4), %eax
        je      lps_nodup__no
        addq    $1, %rdx
        jmp     lps_nodup__j
lps_nodup__inext:
        addq    $1, %rcx
        jmp     lps_nodup__i
lps_nodup__yes:
        movl    $1, %eax
        retq
lps_nodup__no:
        xorl    %eax, %eax
        retq
        .size   lps_nodup, .-lps_nodup
