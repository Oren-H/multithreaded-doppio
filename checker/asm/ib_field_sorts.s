# @function ib_field_sorts

        .text
        .globl  ib_field_sorts
        .type   ib_field_sorts, @function
ib_field_sorts:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $40, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %r12
        movq    %rdx, %r13
        movl    %ecx, %ebp
        movq    %r8, 0(%rsp)
        movq    %r9, 8(%rsp)
ib_field_sorts__loop:
        testq   %r12, %r12
        je      ib_field_sorts__done
        subq    $1, %r12
        movl    (%rbx,%r12,4), %edi
        movq    %rdi, 16(%rsp)
        cmpb    $2, (%r15,%rdi,4)
        jne     ib_field_sorts__ty
        movl    12(%r15,%rdi,4), %edi
ib_field_sorts__ty:
        xorl    %esi, %esi
        leaq    (%r13,%r12), %rdx
        callq   infer
        movq    %rax, %rdi
        leaq    (%r13,%r12), %rsi
        callq   ensure_sort
        testb   $1, 0(%rsp)
        jne     ib_field_sorts__prop
        movl    %eax, %edi
        movl    %ebp, %esi
        callq   lvl_leq
        cmpl    $1, %eax
        je      ib_field_sorts__loop
        cmpl    $2, %eax
        je      cl_decline
        jmp     cl_reject
ib_field_sorts__prop:
        testb   $2, 0(%rsp)
        je      ib_field_sorts__loop
        movq    %rax, 24(%rsp)
        callq   st_mk_lzero
        movl    24(%rsp), %edi
        movl    %eax, %esi
        callq   lvl_equiv
        cmpl    $1, %eax
        je      ib_field_sorts__loop
        movq    8(%rsp), %rdi
        movl    4(%rsp), %esi
        movl    16(%rsp), %edx
        callq   lps_has
        testl   %eax, %eax
        jne     ib_field_sorts__loop
        jmp     cl_reject
ib_field_sorts__done:
        addq    $40, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   ib_field_sorts, .-ib_field_sorts
