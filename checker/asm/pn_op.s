# @function pn_op
        .text
        .globl  pn_op
        .type   pn_op, @function
pn_op:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rsi, %rbp
        leaq    pn_op__field(%rip), %rax
        movzbl  (%rax,%rcx), %eax
        shlq    $7, %rax
        leaq    128(%rdx,%rax), %r12
        leaq    pn_op__hoff(%rip), %rax
        movzwl  (%rax,%rcx,2), %edx
        leaq    pn_op__hlen(%rip), %rax
        movzbl  (%rax,%rcx), %ecx
        leaq    pn_op__lits(%rip), %rax
        addq    %rax, %rdx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $238, %rdx
        movl    $15, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_str
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $253, %rdx
        movl    $9, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        movq    %rbp, %rsi
        callq   pn_blob
        movq    %rax, 0(%r12)
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $262, %rdx
        movl    $12, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        xorl    %r13d, %r13d
        cmpb    $93, (%rbx)
        je      pn_op__prfend
pn_op__prf:
        cmpq    $8, %r13
        jae     cl_exhausted
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        callq   pn_blob
        movq    %rax, 32(%r12,%r13,8)
        addq    $1, %r13
        movq    %rdx, %rbx
        cmpb    $44, (%rbx)
        jne     pn_op__prfend
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $274, %rdx
        movl    $2, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        jmp     pn_op__prf
pn_op__prfend:
        movq    %r13, 8(%r12)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $276, %rdx
        movl    $15, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        xorl    %r13d, %r13d
        cmpb    $93, (%rbx)
        je      pn_op__tpend
pn_op__tp:
        cmpq    $4, %r13
        jae     cl_exhausted
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $291, %rdx
        movl    $8, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        callq   pn_idname
        movq    %rax, (%rsp)
        movq    %rdx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $299, %rdx
        movl    $9, %ecx
        callq   pn_lit
        movq    %rax, %rdi
        movq    %rbp, %rsi
        callq   pn_blob
        shlq    $32, %rax
        orq     (%rsp), %rax
        movq    %rax, 96(%r12,%r13,8)
        addq    $1, %r13
        movq    %rdx, %rbx
        cmpb    $44, 1(%rbx)
        jne     pn_op__tplast
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $308, %rdx
        movl    $3, %ecx
        callq   pn_lit
        movq    %rax, %rbx
        jmp     pn_op__tp
pn_op__tplast:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $311, %rdx
        movl    $2, %ecx
        callq   pn_lit
        movq    %rax, %rbx
pn_op__tpend:
        movq    %r13, 16(%r12)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        leaq    pn_op__lits(%rip), %rdx
        addq    $313, %rdx
        movl    $2, %ecx
        callq   pn_lit
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pn_op, .-pn_op
        .section .rodata
pn_op__hoff:
        .short 0
        .short 28
        .short 56
        .short 84
        .short 118
        .short 153
        .short 182
        .short 210
        .short 315
        .short 342
        .short 376
        .size pn_op__hoff, .-pn_op__hoff
pn_op__hlen:
        .byte 28
        .byte 28
        .byte 28
        .byte 34
        .byte 35
        .byte 29
        .byte 28
        .byte 28
        .byte 27
        .byte 34
        .byte 31
        .size pn_op__hlen, .-pn_op__hlen
pn_op__field:
        .byte 1
        .byte 0
        .byte 2
        .byte 6
        .byte 7
        .byte 3
        .byte 4
        .byte 5
        .byte 8
        .byte 9
        .byte 10
        .size pn_op__field, .-pn_op__field
pn_op__lits:
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 109
        .byte 111
        .byte 100
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 100
        .byte 105
        .byte 118
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 103
        .byte 99
        .byte 100
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 115
        .byte 104
        .byte 105
        .byte 102
        .byte 116
        .byte 76
        .byte 101
        .byte 102
        .byte 116
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 115
        .byte 104
        .byte 105
        .byte 102
        .byte 116
        .byte 82
        .byte 105
        .byte 103
        .byte 104
        .byte 116
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 108
        .byte 97
        .byte 110
        .byte 100
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 108
        .byte 111
        .byte 114
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 78
        .byte 97
        .byte 116
        .byte 46
        .byte 120
        .byte 111
        .byte 114
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 114
        .byte 111
        .byte 111
        .byte 102
        .byte 115
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 34
        .byte 58
        .byte 10
        .byte 44
        .byte 34
        .byte 112
        .byte 114
        .byte 111
        .byte 111
        .byte 102
        .byte 115
        .byte 34
        .byte 58
        .byte 91
        .byte 10
        .byte 44
        .byte 10
        .byte 93
        .byte 44
        .byte 34
        .byte 116
        .byte 121
        .byte 112
        .byte 101
        .byte 80
        .byte 105
        .byte 110
        .byte 115
        .byte 34
        .byte 58
        .byte 91
        .byte 10
        .byte 123
        .byte 34
        .byte 110
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 44
        .byte 34
        .byte 116
        .byte 121
        .byte 112
        .byte 101
        .byte 34
        .byte 58
        .byte 10
        .byte 125
        .byte 44
        .byte 10
        .byte 125
        .byte 10
        .byte 93
        .byte 10
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 83
        .byte 116
        .byte 114
        .byte 105
        .byte 110
        .byte 103
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 83
        .byte 116
        .byte 114
        .byte 105
        .byte 110
        .byte 103
        .byte 46
        .byte 111
        .byte 102
        .byte 76
        .byte 105
        .byte 115
        .byte 116
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .byte 123
        .byte 10
        .byte 34
        .byte 111
        .byte 112
        .byte 34
        .byte 58
        .byte 34
        .byte 67
        .byte 104
        .byte 97
        .byte 114
        .byte 46
        .byte 111
        .byte 102
        .byte 78
        .byte 97
        .byte 116
        .byte 34
        .byte 44
        .byte 10
        .byte 34
        .byte 112
        .byte 105
        .byte 110
        .byte 78
        .byte 97
        .byte 109
        .byte 101
        .byte 34
        .byte 58
        .size pn_op__lits, .-pn_op__lits
