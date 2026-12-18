# @function div_mod_pin

        .text
        .globl  div_mod_pin
        .type   div_mod_pin, @function
div_mod_pin:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $104, %rsp
        movl    %edi, %ebx
        callq   nat_op_guard
        testl   %eax, %eax
        je      cl_decline
        movl    12(%rdx), %r13d
        addq    %r14, %r13
        movl    4(%rdx), %eax
        shrl    $8, %eax
        andl    $255, %eax
        movl    $128, %ecx
        imulq   %rcx, %rax
        addq    $128, %rax
        movq    %rax, 80(%rsp)
        shlq    $5, %rbx
        addq    1080(%r14), %rbx
        movl    8192(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    8364(%r14), %edi
        xorl    %esi, %esi
        movl    8516(%r14), %edx
        xorl    %ecx, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      cl_decline
        movl    8368(%r14), %edi
        xorl    %esi, %esi
        movl    8516(%r14), %edx
        xorl    %ecx, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      cl_decline
        movl    (%r13), %eax
        cmpl    $3, %eax
        ja      cl_exhausted
        movl    %eax, 88(%rsp)
        xorl    %r12d, %r12d
div_mod_pin__stmt:
        cmpl    88(%rsp), %r12d
        jae     div_mod_pin__variants
        leal    (%r12,%r12,4), %ebp
        leaq    4(%r13,%rbp,4), %rbp
        movl    (%rbp), %eax
        cmpl    $2, %eax
        ja      cl_exhausted
        movl    %r12d, %ecx
        shll    $4, %ecx
        movl    %eax, (%rsp,%rcx)
        testl   %eax, %eax
        je      div_mod_pin__eq
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    4(%rbp), %edx
        callq   subst_const0
        movl    %r12d, %ecx
        shll    $4, %ecx
        movl    %eax, 4(%rsp,%rcx)
        cmpl    $2, (%rbp)
        jne     div_mod_pin__eq
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    8(%rbp), %edx
        callq   subst_const0
        movl    %r12d, %ecx
        shll    $4, %ecx
        movl    %eax, 8(%rsp,%rcx)
div_mod_pin__eq:
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    12(%rbp), %edx
        callq   subst_const0
        movl    %r12d, %ecx
        shll    $4, %ecx
        movl    %eax, 12(%rsp,%rcx)
        addl    $1, %r12d
        jmp     div_mod_pin__stmt
div_mod_pin__variants:
        movq    $0, 96(%rsp)
div_mod_pin__variant:
        movq    96(%rsp), %rdi
        callq   pn_variant
        testq   %rax, %rax
        je      cl_decline
        addq    80(%rsp), %rax
        movq    %rax, %rbp
        movq    8(%rbp), %rax
        cmpq    $8, %rax
        ja      cl_exhausted
        movl    %eax, 92(%rsp)
        addl    $1, 532(%r14)
        jb      div_mod_pin__wrap
div_mod_pin__walk:
        xorl    %r12d, %r12d
div_mod_pin__subst:
        cmpl    92(%rsp), %r12d
        jae     div_mod_pin__guards
        movl    8(%rbx), %edi
        movl    20(%rbx), %esi
        movl    32(%rbp,%r12,8), %edx
        callq   subst_const_all
        movl    %eax, 48(%rsp,%r12,4)
        addl    $1, %r12d
        jmp     div_mod_pin__subst
div_mod_pin__guards:
        movl    88(%rsp), %r13d
        movl    92(%rsp), %eax
        cmpl    %eax, %r13d
        cmovaq  %rax, %r13
        movl    0(%rbp), %edi
        callq   pin_term_guard
        testl   %eax, %eax
        je      div_mod_pin__next
        movq    %rbp, %rdi
        callq   dm_tp_guard
        testl   %eax, %eax
        je      div_mod_pin__next
        xorl    %r12d, %r12d
div_mod_pin__cg:
        cmpl    %r13d, %r12d
        jae     div_mod_pin__attempt
        movl    48(%rsp,%r12,4), %edi
        movl    %r12d, %esi
        shll    $4, %esi
        addq    %rsp, %rsi
        callq   dm_cert_guard
        testl   %eax, %eax
        je      div_mod_pin__next
        addl    $1, %r12d
        jmp     div_mod_pin__cg
div_mod_pin__attempt:
        movq    %rbp, %rdi
        callq   dm_tp_check
        testl   %eax, %eax
        je      div_mod_pin__next
        movl    20(%rbx), %edi
        movl    0(%rbp), %esi
        xorl    %edx, %edx
        callq   defeq
        testl   %eax, %eax
        je      div_mod_pin__next
        xorl    %r12d, %r12d
div_mod_pin__cc:
        cmpl    %r13d, %r12d
        jae     div_mod_pin__len
        movl    48(%rsp,%r12,4), %edi
        movl    %r12d, %esi
        shll    $4, %esi
        addq    %rsp, %rsi
        callq   dm_cert_check
        testl   %eax, %eax
        je      div_mod_pin__next
        addl    $1, %r12d
        jmp     div_mod_pin__cc
div_mod_pin__len:
        movl    88(%rsp), %eax
        cmpl    92(%rsp), %eax
        jne     div_mod_pin__next
        addq    $104, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
div_mod_pin__next:
        addq    $1, 96(%rsp)
        jmp     div_mod_pin__variant
div_mod_pin__wrap:
        callq   walk_wrap
        jmp     div_mod_pin__walk
        .size   div_mod_pin, .-div_mod_pin
