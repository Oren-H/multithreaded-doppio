# @function pn_dump

        .text
        .globl  pn_dump
        .type   pn_dump, @function
pn_dump:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %r12
        movq    %rdx, %rbp
        movq    %rsi, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        movl    $47, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $47, %rdx
        movl    $16, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $63, %rdx
        movl    $14, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rbx
        leaq    864(%r14), %rax
        movq    (%rax), %rdi
        movq    8(%rax), %rsi
        callq   st_intern_str
        movq    %rax, 0(%r12)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $77, %rdx
        movl    $16, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $93, %rdx
        movl    $16, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $109, %rdx
        movl    $19, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_sarr
        movq    %rax, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $128, %rdx
        movl    $17, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_sarr
        movq    %rax, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $145, %rdx
        movl    $20, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        cmpb    $93, (%rbx)
        je      pn_dump__resend
pn_dump__res:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $165, %rdx
        movl    $6, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $171, %rdx
        movl    $12, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_sarr
        movq    %rax, %rbx
        cmpb    $44, 1(%rbx)
        jne     pn_dump__reslast
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $183, %rdx
        movl    $3, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        jmp     pn_dump__res
pn_dump__reslast:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $186, %rdx
        movl    $2, %ecx
        callq   pn_lit
        movq    %rax, %rbx
pn_dump__resend:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $188, %rdx
        movl    $11, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        xorl    %r13d, %r13d
pn_dump__op:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movq    %r13, %rcx
        callq   pn_op
        movq    %rax, %rbx
        addq    $1, %r13
        cmpq    $8, %r13
        je      pn_dump__opend
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $183, %rdx
        movl    $3, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        jmp     pn_dump__op
pn_dump__opend:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_dump__lits(%rip), %rdx
        addq    $199, %rdx
        movl    $6, %ecx
        callq   pn_lit
        cmpq    %rbp, %rax
        jne     cl_exhausted
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pn_dump, .-pn_dump
        .section .rodata
pn_dump__lits:

        .byte 123
        .byte 10
        .byte 34
        .byte 102
        .byte 111
        .byte 114
        .byte 109
        .byte 97
        .byte 116
        .byte 34
        .byte 58
        .byte 34
        .byte 99
        .byte 111
        .byte 110
        .byte 45
        .byte 108
        .byte 101
        .byte 99
        .byte 104
        .byte 101
        .byte 45
        .byte 110
        .byte 97
        .byte 116
        .byte 111
        .byte 112
        .byte 45
        .byte 112
        .byte 105
        .byte 110
        .byte 115
        .byte 47
        .byte 52
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 95
        .byte 82
        .byte 69
        .byte 65
        .byte 68
        .byte 77
        .byte 69
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 95
        .byte 114
        .byte 101
        .byte 103
        .byte 101
        .byte 110
        .byte 101
        .byte 114
        .byte 97
        .byte 116
        .byte 101
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 116
        .byte 111
        .byte 111
        .byte 108
        .byte 99
        .byte 104
        .byte 97
        .byte 105
        .byte 110
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 108
        .byte 101
        .byte 97
        .byte 110
        .byte 86
        .byte 101
        .byte 114
        .byte 115
        .byte 105
        .byte 111
        .byte 110
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 114
        .byte 101
        .byte 108
        .byte 117
        .byte 100
        .byte 101
        .byte 70
        .byte 105
        .byte 108
        .byte 101
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 114
        .byte 101
        .byte 108
        .byte 117
        .byte 100
        .byte 101
        .byte 77
        .byte 101
        .byte 109
        .byte 98
        .byte 101
        .byte 114
        .byte 115
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 114
        .byte 101
        .byte 108
        .byte 117
        .byte 100
        .byte 101
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 115
        .byte 34
        .byte 58

        .byte 44
        .byte 10
        .byte 34
        .byte 111
        .byte 114
        .byte 100
        .byte 101
        .byte 114
        .byte 82
        .byte 101
        .byte 115
        .byte 105
        .byte 100
        .byte 117
        .byte 97
        .byte 108
        .byte 34
        .byte 58
        .byte 91
        .byte 10

        .byte 123
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58

        .byte 44
        .byte 34
        .byte 114
        .byte 101
        .byte 115
        .byte 105
        .byte 100
        .byte 117
        .byte 97
        .byte 108
        .byte 34
        .byte 58

        .byte 125
        .byte 44
        .byte 10

        .byte 125
        .byte 10

        .byte 93
        .byte 44
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 115
        .byte 34
        .byte 58
        .byte 91
        .byte 10

        .byte 125
        .byte 10
        .byte 93
        .byte 10
        .byte 125
        .byte 10
        .size pn_dump__lits, .-pn_dump__lits
