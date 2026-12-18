# @function b3_and_pin_ok b3_eqe b3_eql b3_eqll

        .text
        .globl  b3_and_pin_ok
        .type   b3_and_pin_ok, @function
b3_and_pin_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    1080(%r14), %rbx
        imulq   $4, %rdi, %rdi
        leaq    (%rbx,%rdi,8), %rbx
        movq    (%rbx), %rax
        cmpb    $6, %al
        je      b3_and_pin_ok__ind

        movl    8(%rbx), %eax
        movzbl  20(%r15,%rax,4), %ecx
        testl   $128, %ecx
        jne     b3_and_pin_ok__no
        jmp     b3_and_pin_ok__yes

b3_and_pin_ok__ind:
        movq    24(%rbx), %rax
        movq    1112(%r14), %rcx
        leaq    (%rcx,%rax,8), %r12
        movq    (%r12), %rax
        movzwl  %ax, %ecx
        movq    %rax, %rdx
        shrq    $16, %rdx
        movzwl  %dx, %edx
        addl    %edx, %ecx
        shrq    $32, %rax
        movzwl  %ax, %ebp
        addq    $8, %r12
b3_and_pin_ok__s1:
        testl   %ecx, %ecx
        je      b3_and_pin_ok__s2
        movl    8(%r12), %eax
        movzbl  20(%r15,%rax,4), %edx
        testl   $128, %edx
        jne     b3_and_pin_ok__hit
        addq    $32, %r12
        subl    $1, %ecx
        jmp     b3_and_pin_ok__s1
b3_and_pin_ok__s2:
        testl   %ebp, %ebp
        je      b3_and_pin_ok__yes
        movl    8(%r12), %eax
        movzbl  20(%r15,%rax,4), %edx
        testl   $128, %edx
        jne     b3_and_pin_ok__hit
        movl    20(%r12), %eax
        imulq   $2, %rax, %rax
        leaq    32(%r12,%rax,8), %r12
        subl    $1, %ebp
        jmp     b3_and_pin_ok__s2

b3_and_pin_ok__hit:
        movq    (%rbx), %rax
        shrq    $32, %rax
        cmpq    $2, %rax
        jne     b3_and_pin_ok__no
        movq    24(%rbx), %rax
        movq    1112(%r14), %rcx
        leaq    (%rcx,%rax,8), %r12
        movq    (%r12), %rax
        movzwl  %ax, %ecx
        cmpl    $1, %ecx
        jne     b3_and_pin_ok__no
        movq    %rax, %rdx
        shrq    $16, %rdx
        movzwl  %dx, %edx
        cmpl    $1, %edx
        jne     b3_and_pin_ok__no
        shrq    $32, %rax
        movzwl  %ax, %eax
        cmpl    $1, %eax
        jne     b3_and_pin_ok__no
        addq    $8, %r12
        leaq    11008(%r14), %rbx
        movl    $3, %ebp
b3_and_pin_ok__m:
        movzbl  (%r12), %eax
        cmpl    0(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    8(%r12), %eax
        cmpl    4(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    12(%r12), %eax
        movq    1112(%r14), %rcx
        leaq    (%rcx,%rax,8), %r13
        movl    (%r13), %eax
        cmpl    12(%rbx), %eax
        jne     b3_and_pin_ok__no
        addq    $4, %r13
        movl    16(%r12), %edi
        movl    8(%rbx), %esi
        callq   b3_eqe
        testl   %eax, %eax
        je      b3_and_pin_ok__no
        movl    0(%rbx), %eax
        cmpl    $2, %eax
        je      b3_and_pin_ok__ctor
        cmpl    $3, %eax
        je      b3_and_pin_ok__rec
        addq    $32, %r12
        jmp     b3_and_pin_ok__next
b3_and_pin_ok__ctor:
        movl    24(%r12), %eax
        cmpl    24(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    28(%r12), %eax
        cmpl    28(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    20(%r12), %eax
        cmpl    32(%rbx), %eax
        jne     b3_and_pin_ok__no
        addq    $32, %r12
        jmp     b3_and_pin_ok__next
b3_and_pin_ok__rec:
        movl    24(%r12), %eax
        cmpl    24(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    28(%r12), %eax
        cmpl    28(%rbx), %eax
        jne     b3_and_pin_ok__no
        movl    (%r12), %eax
        xorl    %ecx, %ecx
        testl   $256, %eax
        setne   %cl
        cmpl    32(%rbx), %ecx
        jne     b3_and_pin_ok__no
        movl    20(%r12), %eax
        cmpl    36(%rbx), %eax
        jne     b3_and_pin_ok__no
        addq    $32, %r12
        movq    $0, (%rsp)
b3_and_pin_ok__rl:
        movq    (%rsp), %rax
        cmpl    36(%rbx), %eax
        je      b3_and_pin_ok__next
        imulq   $32, %rax, %rcx
        leaq    40(%rbx,%rcx), %rcx
        movl    (%r12), %edx
        cmpl    0(%rcx), %edx
        jne     b3_and_pin_ok__no
        movl    4(%r12), %edx
        cmpl    4(%rcx), %edx
        jne     b3_and_pin_ok__no
        cmpl    $0, 8(%rcx)
        jne     b3_and_pin_ok__no
        movl    8(%r12), %edi
        movl    20(%rcx), %esi
        callq   b3_eqe
        testl   %eax, %eax
        je      b3_and_pin_ok__no
        addq    $16, %r12
        addq    $1, (%rsp)
        jmp     b3_and_pin_ok__rl
b3_and_pin_ok__next:
        addq    $128, %rbx
        subl    $1, %ebp
        jne     b3_and_pin_ok__m
b3_and_pin_ok__yes:
        movl    $1, %eax
        jmp     b3_and_pin_ok__out
b3_and_pin_ok__no:
        xorl    %eax, %eax
b3_and_pin_ok__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   b3_and_pin_ok, .-b3_and_pin_ok

        .type   b3_eqe, @function
b3_eqe:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movl    (%r15,%rsi,4), %eax
        testl   $512, %eax
        jne     b3_eqe__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
b3_eqe__lp:
        movl    (%r15,%rdi,4), %ecx
        testl   $512, %ecx
        je      b3_eqe__no
        cmpb    %al, %cl
        jne     b3_eqe__no
        movzbl  %al, %eax
        cmpl    $5, %eax
        je      b3_eqe__two
        cmpl    $7, %eax
        je      b3_eqe__two
        cmpl    $6, %eax
        je      b3_eqe__two
        cmpl    $4, %eax
        je      b3_eqe__const
        cmpl    $3, %eax
        je      b3_eqe__sort
        cmpl    $2, %eax
        je      b3_eqe__fvar
        jmp     cl_exhausted
b3_eqe__two:
        subq    $24, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movl    4(%r15,%rdi,4), %edi
        movl    4(%r15,%rsi,4), %esi
        callq   b3_eqe
        testl   %eax, %eax
        je      b3_eqe__pop
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        addq    $24, %rsp
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     b3_eqe
b3_eqe__pop:
        addq    $24, %rsp
        retq
b3_eqe__const:
        movl    8(%r15,%rdi,4), %eax
        cmpl    8(%r15,%rsi,4), %eax
        jne     b3_eqe__no
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     b3_eqll
b3_eqe__sort:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     b3_eql
b3_eqe__fvar:
        movl    8(%r15,%rdi,4), %eax
        cmpl    8(%r15,%rsi,4), %eax
        jne     b3_eqe__no
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     b3_eqe
b3_eqe__no:
        xorl    %eax, %eax
        retq
        .size   b3_eqe, .-b3_eqe

        .type   b3_eql, @function
b3_eql:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movq    (%r15,%rsi,4), %rax
        testl   $512, %eax
        jne     b3_eql__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
b3_eql__lp:
        movq    (%r15,%rdi,4), %rcx
        testl   $512, %ecx
        je      b3_eql__no
        cmpb    %al, %cl
        jne     b3_eql__no
        movzbl  %al, %eax
        cmpl    $20, %eax
        je      b3_eql__param
        cmpl    $17, %eax
        je      b3_eql__succ
        cmpl    $18, %eax
        je      b3_eql__two
        cmpl    $19, %eax
        je      b3_eql__two
        jmp     cl_exhausted
b3_eql__succ:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        jmp     b3_eql
b3_eql__two:
        subq    $24, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        callq   b3_eql
        testl   %eax, %eax
        je      b3_eql__pop
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        addq    $24, %rsp
        movl    12(%r15,%rdi,4), %edi
        movl    12(%r15,%rsi,4), %esi
        jmp     b3_eql
b3_eql__pop:
        addq    $24, %rsp
        retq

b3_eql__param:
        movl    8(%r15,%rdi,4), %edi
        movl    8(%r15,%rsi,4), %esi
        movl    12(%rbx), %r8d
        xorl    %ecx, %ecx
b3_eql__pj:
        cmpl    %r8d, %ecx
        je      b3_eql__pjend
        cmpl    16(%rbx,%rcx,4), %esi
        je      b3_eql__pjend
        addl    $1, %ecx
        jmp     b3_eql__pj
b3_eql__pjend:
        xorl    %edx, %edx
b3_eql__ri:
        cmpl    %r8d, %edx
        je      b3_eql__riend
        cmpl    (%r13,%rdx,4), %edi
        je      b3_eql__riend
        addl    $1, %edx
        jmp     b3_eql__ri
b3_eql__riend:
        cmpl    %r8d, %ecx
        je      b3_eql__pnone
        cmpl    %r8d, %edx
        je      b3_eql__isnum
        xorl    %eax, %eax
        cmpl    %ecx, %edx
        sete    %al
        retq
b3_eql__pnone:
        cmpl    %r8d, %edx
        je      b3_eql__names
        movl    %esi, %edi
        movl    %edx, %ecx
        jmp     b3_eql__isnum
b3_eql__names:
        xorl    %eax, %eax
        cmpl    %esi, %edi
        sete    %al
        retq

b3_eql__isnum:
        movzbl  (%r15,%rdi,4), %eax
        cmpl    $26, %eax
        jne     b3_eql__no
        movl    8(%r15,%rdi,4), %eax
        cmpl    8452(%r14), %eax
        jne     b3_eql__no
        cmpq    24(%r15,%rdi,4), %rcx
        jne     b3_eql__no
        movl    $1, %eax
        retq
b3_eql__no:
        xorl    %eax, %eax
        retq
        .size   b3_eql, .-b3_eql

        .type   b3_eqll, @function
b3_eqll:
        cmpq    56(%r14), %rsp
        jb      cl_exhausted
        movq    (%r15,%rsi,4), %rax
        testl   $512, %eax
        jne     b3_eqll__lp
        xorl    %eax, %eax
        cmpq    %rsi, %rdi
        sete    %al
        retq
b3_eqll__lp:
        movq    (%r15,%rdi,4), %rcx
        testl   $512, %ecx
        je      b3_eqll__no
        cmpb    %al, %cl
        jne     b3_eqll__no
        movq    8(%r15,%rdi,4), %rax
        cmpq    8(%r15,%rsi,4), %rax
        jne     b3_eqll__no
        subq    $40, %rsp
        movq    %rdi, (%rsp)
        movq    %rsi, 8(%rsp)
        movq    $0, 16(%rsp)
        movq    %rax, 24(%rsp)
b3_eqll__loop:
        movq    16(%rsp), %rax
        cmpq    24(%rsp), %rax
        je      b3_eqll__yes
        movq    (%rsp), %rdi
        movq    8(%rsp), %rsi
        leaq    (%r15,%rdi,4), %r8
        leaq    (%r15,%rsi,4), %r9
        movl    16(%r8,%rax,4), %edi
        movl    16(%r9,%rax,4), %esi
        callq   b3_eql
        testl   %eax, %eax
        je      b3_eqll__pop
        addq    $1, 16(%rsp)
        jmp     b3_eqll__loop
b3_eqll__yes:
        movl    $1, %eax
b3_eqll__pop:
        addq    $40, %rsp
        retq
b3_eqll__no:
        xorl    %eax, %eax
        retq
        .size   b3_eqll, .-b3_eqll
