# @function pv_tele

        .text
        .globl  pv_tele
        .type   pv_tele, @function
pv_tele:
        xorl    %eax, %eax
        movl    %edi, %ecx
pv_tele__loop:
        movzbl  (%r15,%rcx,4), %edx
        cmpl    $7, %edx
        jne     pv_tele__end
        movl    8(%r15,%rcx,4), %edx
        cmpq    %rcx, %rdx
        jae     cl_exhausted
        movq    %rdx, %rcx
        addq    $1, %rax
        jmp     pv_tele__loop
pv_tele__end:
        cmpl    $3, %edx
        sete    %dl
        movzbl  %dl, %edx
        retq
        .size   pv_tele, .-pv_tele
