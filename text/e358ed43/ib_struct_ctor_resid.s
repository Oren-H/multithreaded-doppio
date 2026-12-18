# @function ib_struct_ctor_resid

        .text
        .globl  ib_struct_ctor_resid
        .type   ib_struct_ctor_resid, @function
ib_struct_ctor_resid:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $24, %rsp
        movq    %r8, 0(%rsp)
        movl    %edi, %edi
        movq    %rdi, 8(%rsp)
        movq    %rdx, %rbp
        movq    %rcx, %r12
        movl    %r9d, %r13d
        movq    %rsi, %rdi
        callq   ib_param_levels
        movq    8(%rsp), %rdi
        movl    %eax, %esi
        callq   st_mk_const
        movl    %eax, %ebx
        leaq    (%r12,%rbp), %rax
        movq    %rax, 8(%rsp)
ib_struct_ctor_resid__ps:
        movq    8(%rsp), %rdi
        cmpq    %r12, %rdi
        je      ib_struct_ctor_resid__spine
        subq    $1, %rdi
        movq    %rdi, 8(%rsp)
        callq   st_mk_bvar
        jmp     ib_struct_ctor_resid__ps
ib_struct_ctor_resid__spine:
        movl    %r13d, %edi
        callq   spine_len
        cmpl    %ebx, %edx
        jne     ib_struct_ctor_resid__no
        movq    0(%rsp), %rcx
        addq    %rbp, %rcx
        cmpq    %rcx, %rax
        jne     ib_struct_ctor_resid__no
        movl    %r13d, %edx
ib_struct_ctor_resid__args:
        testq   %rax, %rax
        je      ib_struct_ctor_resid__yes
        subq    $1, %rax
        movl    8(%r15,%rdx,4), %ecx
        movl    4(%r15,%rdx,4), %edx
        cmpq    %rbp, %rax
        jae     ib_struct_ctor_resid__args
        cmpb    $1, (%r15,%rcx,4)
        jne     ib_struct_ctor_resid__no
        leaq    -1(%r12,%rbp), %rsi
        subq    %rax, %rsi
        cmpq    %rsi, 8(%r15,%rcx,4)
        jne     ib_struct_ctor_resid__no
        jmp     ib_struct_ctor_resid__args
ib_struct_ctor_resid__yes:
        movl    $1, %eax
        jmp     ib_struct_ctor_resid__out
ib_struct_ctor_resid__no:
        xorl    %eax, %eax
ib_struct_ctor_resid__out:
        addq    $24, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   ib_struct_ctor_resid, .-ib_struct_ctor_resid
