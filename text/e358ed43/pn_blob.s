# @function pn_blob

        .text
        .globl  pn_blob
        .type   pn_blob, @function
pn_blob:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rsi, %rbp
        leaq    pn_blob__lits(%rip), %rdx
        movl    $8, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   ps_nat
        movq    %rax, (%rsp)
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_blob__lits(%rip), %rdx
        addq    $8, %rdx
        movl    $13, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        movq    840(%r14), %r12
        addq    $32768, %r12
        xorl    %r13d, %r13d
pn_blob__entry:
        cmpq    $131072, %r13
        jae     cl_exhausted
        movq    %rbx, %rdi
        movq    %r13, %rsi
        callq   pn_entry
        movq    %rax, (%r12,%r13,8)
        addq    $1, %r13
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pn_blob__close
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_blob__lits(%rip), %rdx
        addq    $21, %rdx
        movl    $2, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        jmp     pn_blob__entry
pn_blob__close:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_blob__lits(%rip), %rdx
        addq    $23, %rdx
        movl    $4, %ecx
        callq   pn_lit
        movq    %rax, %rdx
        movq    (%rsp), %rcx
        cmpq    %r13, %rcx
        jae     cl_exhausted
        movq    (%r12,%rcx,8), %rax
        movq    %rax, %rcx
        shrq    $32, %rcx
        cmpq    $3, %rcx
        jne     cl_exhausted
        movl    %eax, %eax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pn_blob, .-pn_blob
        .section .rodata
pn_blob__lits:

        .byte 123
        .byte 34
        .byte 114
        .byte 111
        .byte 111
        .byte 116
        .byte 34
        .byte 58

        .byte 44
        .byte 34
        .byte 101
        .byte 110
        .byte 116
        .byte 114
        .byte 105
        .byte 101
        .byte 115
        .byte 34
        .byte 58
        .byte 91
        .byte 10

        .byte 44
        .byte 10

        .byte 10
        .byte 93
        .byte 125
        .byte 10
        .size pn_blob__lits, .-pn_blob__lits
