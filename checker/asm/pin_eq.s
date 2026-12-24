# @function pin_eqe pin_eql pin_eqll
        .text
        .globl  pin_eqe
        .type   pin_eqe, @function
pin_eqe:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movl    (%r15,%rsi,4), %eax
        testl   $512, %eax
        jne     pin_eqe__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
pin_eqe__lp:
        movzbl  (%r15,%rdi,4), %ecx
        movzbl  %al, %eax
        cmpl    %eax, %ecx
        jne     pin_eqe__no
        cmpl    $5, %eax
        je      pin_eqe__two
        cmpl    $7, %eax
        je      pin_eqe__two
        cmpl    $6, %eax
        je      pin_eqe__two
        cmpl    $4, %eax
        je      pin_eqe__const
        cmpl    $3, %eax
        je      pin_eqe__sort
        cmpl    $2, %eax
        je      pin_eqe__fvar
        jmp     cl_exhausted
pin_eqe__two:
        subq    $24, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movq    %rdx, 16(%rsp)
        movl    4(%r15,%rdi,4), %edi
        movl    4(%r15,%rsi,4), %esi
        callq   pin_eqe
        testl   %eax, %eax
        je      pin_eqe__pop
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        movq    16(%rsp), %rdx
        addq    $24, %rsp
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     pin_eqe
pin_eqe__pop:
        addq    $24, %rsp
        retq
pin_eqe__const:
        movl    8(%r15,%rdi,4), %eax
        cmpl    8(%r15,%rsi,4), %eax
        jne     pin_eqe__no
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     pin_eqll
pin_eqe__sort:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     pin_eql
pin_eqe__fvar:
        movl    8(%r15,%rdi,4), %eax
        cmpl    8(%r15,%rsi,4), %eax
        jne     pin_eqe__no
        cmpl    $536870912, %eax
        jae     cl_exhausted
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     pin_eqe
pin_eqe__no:
        xorl    %eax, %eax
        retq
        .size   pin_eqe, .-pin_eqe

        .globl  pin_eql
        .type   pin_eql, @function
pin_eql:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movq    (%r15,%rsi,4), %rax
        testl   $512, %eax
        jne     pin_eql__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
pin_eql__lp:
        movzbl  (%r15,%rdi,4), %ecx
        movzbl  %al, %eax
        cmpl    %eax, %ecx
        jne     pin_eql__no
        cmpl    $20, %eax
        je      pin_eql__param
        cmpl    $17, %eax
        je      pin_eql__succ
        cmpl    $18, %eax
        je      pin_eql__two
        cmpl    $19, %eax
        je      pin_eql__two
        jmp     cl_exhausted
pin_eql__succ:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     pin_eql
pin_eql__two:
        subq    $24, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movq    %rdx, 16(%rsp)
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        callq   pin_eql
        testl   %eax, %eax
        je      pin_eql__pop
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        movq    16(%rsp), %rdx
        addq    $24, %rsp
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     pin_eql
pin_eql__pop:
        addq    $24, %rsp
        retq
pin_eql__param:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        movq    (%rdx), %rcx
        movq    8(%rdx), %r8
        xorl    %eax, %eax
pin_eql__pj:
        cmpq    %rcx, %rax
        je      pin_eql__pnone
        cmpl    (%r8,%rax,4), %esi
        je      pin_eql__pfound
        addq    $1, %rax
        jmp     pin_eql__pj
pin_eql__pfound:
        movq    16(%rdx), %r9
        movl    (%r9,%rax,4), %esi
pin_eql__pnone:
        xorl    %eax, %eax
        cmpl    %esi, %edi
        sete    %al
        retq
pin_eql__no:
        xorl    %eax, %eax
        retq
        .size   pin_eql, .-pin_eql

        .globl  pin_eqll
        .type   pin_eqll, @function
pin_eqll:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movq    (%r15,%rsi,4), %rax
        testl   $512, %eax
        jne     pin_eqll__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
pin_eqll__lp:
        movzbl  (%r15,%rdi,4), %ecx
        movzbl  %al, %eax
        cmpl    %eax, %ecx
        jne     pin_eqll__no
        movq    8(%r15,%rdi,4), %rax
        cmpq    8(%r15,%rsi,4), %rax
        jne     pin_eqll__no
        subq    $40, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movq    $0, 16(%rsp)
        movq    %rax, 24(%rsp)
        movq    %rdx, 32(%rsp)
pin_eqll__loop:
        movq    16(%rsp), %rax
        cmpq    24(%rsp), %rax
        je      pin_eqll__yes
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        leaq    (%r15,%rdi,4), %r8
        leaq    (%r15,%rsi,4), %r9
        movl    16(%r8,%rax,4), %edi
        movl    16(%r9,%rax,4), %esi
        movq    32(%rsp), %rdx
        callq   pin_eql
        testl   %eax, %eax
        je      pin_eqll__pop
        addq    $1, 16(%rsp)
        jmp     pin_eqll__loop
pin_eqll__yes:
        movl    $1, %eax
pin_eqll__pop:
        addq    $40, %rsp
        retq
pin_eqll__no:
        xorl    %eax, %eax
        retq
        .size   pin_eqll, .-pin_eqll
