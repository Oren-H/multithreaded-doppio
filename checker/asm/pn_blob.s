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
        cmpl    $576791131, (%rbx)
        jne     pn_blob__other
        cmpb    $44, 4(%rbx)
        jne     pn_blob__any
        leaq    5(%rbx), %rdi
        movl    (%rdi), %eax
        xorl    $808464432, %eax
        leal    1987475062(%rax), %edx
        orl     %eax, %edx
        andl    $-2139062144, %edx
        je      pn_blob__f_four
        testb   %al, %al
        je      pn_blob__any
        bswapl  %edx
        bsrl    %edx, %ecx
        xorl    $31, %ecx
        je      pn_blob__any
        movl    %ecx, %edx
        shrl    $3, %edx
        addq    %rdx, %rdi
        negl    %ecx
        shll    %cl, %eax
pn_blob__f_val:
        imull   $2561, %eax, %eax
        shrl    $8, %eax
        andl    $16711935, %eax
        imull   $6553601, %eax, %eax
        shrl    $16, %eax
        cmpq    %r13, %rax
        jae     pn_blob__any
        cmpl    $3, 4(%r12,%rax,8)
        jne     pn_blob__any
        movl    (%r12,%rax,8), %r8d
        cmpb    $44, (%rdi)
        jne     pn_blob__any
        addq    $1, %rdi
        movl    (%rdi), %eax
        xorl    $808464432, %eax
        leal    1987475062(%rax), %edx
        orl     %eax, %edx
        andl    $-2139062144, %edx
        je      pn_blob__g_four
        testb   %al, %al
        je      pn_blob__any
        bswapl  %edx
        bsrl    %edx, %ecx
        xorl    $31, %ecx
        je      pn_blob__any
        movl    %ecx, %edx
        shrl    $3, %edx
        addq    %rdx, %rdi
        negl    %ecx
        shll    %cl, %eax
pn_blob__g_val:
        imull   $2561, %eax, %eax
        shrl    $8, %eax
        andl    $16711935, %eax
        imull   $6553601, %eax, %eax
        shrl    $16, %eax
        cmpq    %r13, %rax
        jae     pn_blob__any
        cmpl    $3, 4(%r12,%rax,8)
        jne     pn_blob__any
        movl    (%r12,%rax,8), %esi
        cmpb    $93, (%rdi)
        jne     pn_blob__any
        leaq    1(%rdi), %rbx
        movl    %r8d, %edi
        callq   st_mk_app
pn_blob__made:
        movl    %eax, (%r12,%r13,8)
        movl    $3, 4(%r12,%r13,8)
pn_blob__next:
        addq    $1, %r13
        cmpw    $2604, (%rbx)
        jne     pn_blob__last
        addq    $2, %rbx
        cmpq    %rbp, %rbx
        jbe     pn_blob__entry
        jmp     cl_exhausted
pn_blob__f_four:
        testb   %al, %al
        je      pn_blob__any
        addq    $4, %rdi
        jmp     pn_blob__f_val
pn_blob__g_four:
        testb   %al, %al
        je      pn_blob__any
        addq    $4, %rdi
        jmp     pn_blob__g_val
pn_blob__other:
        movl    (%rbx), %r9d
        cmpl    $1634476635, %r9d
        jne     pn_blob__fa
        cmpl    $740453729, 3(%rbx)
        jne     pn_blob__any
        leaq    7(%rbx), %rdi
        jmp     pn_blob__pair
pn_blob__fa:
        cmpl    $1634083419, %r9d
        jne     pn_blob__any
        cmpw    $11298, 4(%rbx)
        jne     pn_blob__any
        leaq    6(%rbx), %rdi
pn_blob__pair:
        movl    (%rdi), %eax
        xorl    $808464432, %eax
        leal    1987475062(%rax), %edx
        orl     %eax, %edx
        andl    $-2139062144, %edx
        je      pn_blob__h_four
        testb   %al, %al
        je      pn_blob__any
        bswapl  %edx
        bsrl    %edx, %ecx
        xorl    $31, %ecx
        je      pn_blob__any
        movl    %ecx, %edx
        shrl    $3, %edx
        addq    %rdx, %rdi
        negl    %ecx
        shll    %cl, %eax
pn_blob__h_val:
        imull   $2561, %eax, %eax
        shrl    $8, %eax
        andl    $16711935, %eax
        imull   $6553601, %eax, %eax
        shrl    $16, %eax
        cmpq    %r13, %rax
        jae     pn_blob__any
        cmpl    $3, 4(%r12,%rax,8)
        jne     pn_blob__any
        movl    (%r12,%rax,8), %r8d
        cmpb    $44, (%rdi)
        jne     pn_blob__any
        addq    $1, %rdi
        movl    (%rdi), %eax
        xorl    $808464432, %eax
        leal    1987475062(%rax), %edx
        orl     %eax, %edx
        andl    $-2139062144, %edx
        je      pn_blob__i_four
        testb   %al, %al
        je      pn_blob__any
        bswapl  %edx
        bsrl    %edx, %ecx
        xorl    $31, %ecx
        je      pn_blob__any
        movl    %ecx, %edx
        shrl    $3, %edx
        addq    %rdx, %rdi
        negl    %ecx
        shll    %cl, %eax
pn_blob__i_val:
        imull   $2561, %eax, %eax
        shrl    $8, %eax
        andl    $16711935, %eax
        imull   $6553601, %eax, %eax
        shrl    $16, %eax
        cmpq    %r13, %rax
        jae     pn_blob__any
        cmpl    $3, 4(%r12,%rax,8)
        jne     pn_blob__any
        movl    (%r12,%rax,8), %esi
        cmpb    $93, (%rdi)
        jne     pn_blob__any
        leaq    1(%rdi), %rbx
        movl    %r8d, %edi
        cmpl    $1634083419, %r9d
        je      pn_blob__mk_pi
        callq   st_mk_lam
        jmp     pn_blob__made
pn_blob__mk_pi:
        callq   st_mk_pi
        jmp     pn_blob__made
pn_blob__h_four:
        testb   %al, %al
        je      pn_blob__any
        addq    $4, %rdi
        jmp     pn_blob__h_val
pn_blob__i_four:
        testb   %al, %al
        je      pn_blob__any
        addq    $4, %rdi
        jmp     pn_blob__i_val
pn_blob__any:
        movq    %rbx, %rdi
        movq    %r13, %rsi
        callq   pn_entry
        movq    %rax, (%r12,%r13,8)
        movq    %rdx, %rbx
        jmp     pn_blob__next
pn_blob__last:
        cmpb    $44, (%rbx)
        je      cl_exhausted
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
