# @function ib_check_struct_doms

        .text
        .globl  ib_check_struct_doms
        .type   ib_check_struct_doms, @function
ib_check_struct_doms:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbp
        movq    %rsi, %r12
        movq    %rdx, %r13
        movq    %rcx, %rbx
ib_check_struct_doms__loop:
        testq   %r13, %r13
        je      ib_check_struct_doms__yes
        subq    $1, %r13
        movl    (%rbp,%r13,4), %edi
        cmpb    $2, (%r15,%rdi,4)
        jne     ib_check_struct_doms__a
        movl    12(%r15,%rdi,4), %edi
ib_check_struct_doms__a:
        movl    (%r12,%r13,4), %esi
        cmpb    $2, (%r15,%rsi,4)
        jne     ib_check_struct_doms__b
        movl    12(%r15,%rsi,4), %esi
ib_check_struct_doms__b:
        leaq    (%rbx,%r13), %rdx
        callq   defeq
        testl   %eax, %eax
        jne     ib_check_struct_doms__loop
        xorl    %eax, %eax
        jmp     ib_check_struct_doms__out
ib_check_struct_doms__yes:
        movl    $1, %eax
ib_check_struct_doms__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   ib_check_struct_doms, .-ib_check_struct_doms
