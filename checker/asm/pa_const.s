# @function pa_const

        .text
        .globl  pa_const
        .type   pa_const, @function
pa_const:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %rdi
        subq    $8, %rsp
        movq    1024(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    (%r10,%rsi,4), %ebx
        testl   %ebx, %ebx
        je      cl_reject
        movq    %rdx, %rbp
        movq    %rcx, %r12
        movq    %rax, %r8
        movq    1032(%r14), %r9
        xorl    %ecx, %ecx
        movl    %ecx, 4032(%r14)
pa_const__loop:
        cmpq    %r12, %rcx
        jae     pa_const__done
        movq    (%rbp,%rcx,8), %rax
        cmpq    %r8, %rax
        jae     cl_reject
        movl    $-2147483648, %r11d
        cmpq    $131072, %rax
        jae     pa_const__lmask1
        movl    57741376(%r14,%rax,4), %r11d
pa_const__lmask1:
        orl     %r11d, 4032(%r14)
        movl    (%r9,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movl    %eax, (%rbp,%rcx,4)
        addq    $1, %rcx
        jmp     pa_const__loop
pa_const__done:
        movq    1040(%r14), %r10
        movq    8(%rsp), %rcx
        cmpl    $0, (%r10,%rcx,4)
        jne     cl_reject
        movq    %rbp, %rdi
        movq    %r12, %rsi
        callq   st_mk_llist
        movl    %ebx, %edi
        movl    %eax, %esi
        callq   st_mk_const
        addq    $8, %rsp
        popq    %rcx
        popq    %r12
        popq    %rbp
        popq    %rbx
        movq    1040(%r14), %rdx
        cmpq    4048(%r14), %rcx
        jae     pa_const__xmask2
        movl    4032(%r14), %r8d
        movl    %r8d, -536868800(%rdx,%rcx,4)
pa_const__xmask2:
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1064(%r14), %rcx
        jne     pa_gap
        addq    $1, 1064(%r14)
        retq
        .size   pa_const, .-pa_const
