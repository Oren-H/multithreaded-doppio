# @function sg_try sg_loop str_cert_pin of_list_gate

        .text
        .globl  sg_try
        .type   sg_try, @function
sg_try:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rsi, %rbx
        movq    %rdi, %rbp
        movq    %rdx, %r13
        movl    12(%rbx), %eax
        movq    8(%rbp), %rcx
        cmpq    %rcx, %rax
        cmovaq  %rcx, %rax
        movl    %eax, (%rsp)
        xorl    %r12d, %r12d
sg_try__cg:
        cmpl    (%rsp), %r12d
        jae     sg_try__pins
        movl    (%r13,%r12,8), %edi
        movq    %r12, %rsi
        shlq    $6, %rsi
        addq    16(%rbx), %rsi
        movl    (%rbx), %edx
        movl    4(%rbx), %ecx
        callq   sg_cert_guard
        testl   %eax, %eax
        je      sg_try__no
        addq    $1, %r12
        jmp     sg_try__cg
sg_try__pins:
        movq    %rbp, %rdi
        callq   dm_tp_guard
        testl   %eax, %eax
        je      sg_try__no
        cmpl    $0, 8(%rbx)
        je      sg_try__types
        movl    0(%rbp), %edi
        callq   pin_term_guard
        testl   %eax, %eax
        je      sg_try__no
sg_try__types:
        movq    %rbp, %rdi
        callq   dm_tp_check
        testl   %eax, %eax
        je      sg_try__no
        movl    8(%rbx), %edi
        testl   %edi, %edi
        je      sg_try__certs
        movl    0(%rbp), %esi
        xorl    %edx, %edx
        callq   defeq
        testl   %eax, %eax
        je      sg_try__no
sg_try__certs:
        xorl    %r12d, %r12d
sg_try__cc:
        cmpl    (%rsp), %r12d
        jae     sg_try__len
        movl    (%r13,%r12,8), %edi
        movq    %r12, %rsi
        shlq    $6, %rsi
        addq    16(%rbx), %rsi
        movl    (%rbx), %edx
        movl    4(%rbx), %ecx
        callq   sg_cert_check
        testl   %eax, %eax
        je      sg_try__no
        addq    $1, %r12
        jmp     sg_try__cc
sg_try__len:
        movl    12(%rbx), %eax
        cmpq    8(%rbp), %rax
        jne     sg_try__no
        movl    $1, %eax
        jmp     sg_try__out
sg_try__no:
        xorl    %eax, %eax
sg_try__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   sg_try, .-sg_try

        .globl  sg_loop
        .type   sg_loop, @function
sg_loop:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        xorl    %r13d, %r13d
sg_loop__variant:
        movq    %r13, %rdi
        callq   pn_variant
        testq   %rax, %rax
        je      cl_decline
        addq    24(%rbx), %rax
        movq    %rax, %rbp
        cmpq    $8, 8(%rbp)
        ja      cl_exhausted
        leaq    32(%rbp), %rdx
        cmpl    $0, (%rbx)
        je      sg_loop__try
        addl    $1, 532(%r14)
        jb      sg_loop__wrap
sg_loop__walk:
        xorl    %r12d, %r12d
sg_loop__subst:
        cmpq    8(%rbp), %r12
        jae     sg_loop__done
        movl    (%rbx), %edi
        movl    4(%rbx), %esi
        movl    32(%rbp,%r12,8), %edx
        callq   subst_const_all
        movl    %eax, %eax
        movq    %rax, 32(%rbx,%r12,8)
        addq    $1, %r12
        jmp     sg_loop__subst
sg_loop__done:
        leaq    32(%rbx), %rdx
sg_loop__try:
        movq    %rbp, %rdi
        movq    %rbx, %rsi
        callq   sg_try
        testl   %eax, %eax
        jne     sg_loop__out
        addq    $1, %r13
        jmp     sg_loop__variant
sg_loop__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
sg_loop__wrap:
        callq   walk_wrap
        jmp     sg_loop__walk
        .size   sg_loop, .-sg_loop

        .globl  str_cert_pin
        .type   str_cert_pin, @function
str_cert_pin:
        subq    $104, %rsp
        callq   sg_str_env
        testl   %eax, %eax
        je      cl_decline
        movl    $0, (%rsp)
        movl    $0, 4(%rsp)
        movl    %eax, 8(%rsp)
        movl    $6, 12(%rsp)
        leaq    20480(%r14), %rax
        movq    %rax, 16(%rsp)
        movl    $128, %eax
        shlq    $3, %rax
        addq    $128, %rax
        movq    %rax, 24(%rsp)
        movq    %rsp, %rdi
        callq   sg_loop
        addq    $104, %rsp
        retq
        .size   str_cert_pin, .-str_cert_pin

        .globl  of_list_gate
        .type   of_list_gate, @function
of_list_gate:
        pushq   %rbx
        subq    $96, %rsp
        movl    %edi, %ebx
        shlq    $5, %rbx
        addq    1080(%r14), %rbx
        movl    8276(%r14), %edi
        xorl    %esi, %esi
        movl    8484(%r14), %edx
        movl    $1, %ecx
        callq   nat_shape
        testl   %eax, %eax
        je      cl_decline
        movl    8276(%r14), %edi
        xorl    %esi, %esi
        movl    21396(%r14), %edx
        xorl    %ecx, %ecx
        callq   field0_ok
        testl   %eax, %eax
        je      cl_decline
        movl    21392(%r14), %edi
        xorl    %esi, %esi
        movl    14996(%r14), %edx
        movl    $1, %ecx
        callq   field0_ok
        testl   %eax, %eax
        je      cl_decline
        movl    14996(%r14), %edi
        movl    $1, %esi
        movl    15000(%r14), %edx
        movl    $1, %ecx
        callq   field0_ok
        testl   %eax, %eax
        je      cl_decline
        movl    15000(%r14), %edi
        movl    $1, %esi
        movl    8468(%r14), %edx
        xorl    %ecx, %ecx
        callq   field0_ok
        testl   %eax, %eax
        je      cl_decline
        movl    12(%rbx), %eax
        movq    1112(%r14), %rcx
        cmpl    $0, (%rcx,%rax,8)
        jne     cl_decline
        movl    8(%rbx), %eax
        movl    %eax, (%rsp)
        movl    20(%rbx), %ecx
        movl    %ecx, 4(%rsp)
        cmpl    8260(%r14), %eax
        jne     of_list_gate__char
        movl    16(%rbx), %eax
        cmpl    8496(%r14), %eax
        jne     cl_decline
        callq   str_table_ok
        testl   %eax, %eax
        je      cl_decline
        callq   sg_str_env
        testl   %eax, %eax
        je      cl_decline
        movl    %eax, 8(%rsp)
        movl    (%rsp), %edi
        movl    4(%rsp), %esi
        movl    21376(%r14), %edx
        callq   subst_const0
        movl    %eax, %edi
        movl    21380(%r14), %esi
        movl    $1, %edx
        callq   defeq
        testl   %eax, %eax
        je      cl_decline
        movl    $6, 12(%rsp)
        leaq    20864(%r14), %rax
        movq    %rax, 16(%rsp)
        movl    $9, %eax
        jmp     of_list_gate__run
of_list_gate__char:
        movl    16(%rbx), %eax
        cmpl    8492(%r14), %eax
        jne     cl_decline
        callq   nat_lit_ok
        testl   %eax, %eax
        je      cl_decline
        movl    8324(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    8192(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    8360(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    8364(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    $0, 8(%rsp)
        movl    $2, 12(%rsp)
        leaq    21248(%r14), %rax
        movq    %rax, 16(%rsp)
        movl    $10, %eax
of_list_gate__run:
        movl    $128, %ecx
        imulq   %rcx, %rax
        addq    $128, %rax
        movq    %rax, 24(%rsp)
        movq    %rsp, %rdi
        callq   sg_loop
        addq    $96, %rsp
        popq    %rbx
        retq
        .size   of_list_gate, .-of_list_gate
