# @function pa_ind_res

        .text
        .globl  pa_ind_res
        .type   pa_ind_res, @function
pa_ind_res:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %r12
        movq    16(%r12), %rbx
        movq    24(%r12), %rbp
pa_ind_res__ty:
        testq   %rbp, %rbp
        je      pa_ind_res__ct0
        movq    104(%rbx), %rax
        orq     88(%rbx), %rax
        orq     96(%rbx), %rax
        shrq    $32, %rax
        jne     cl_decline
        movq    8(%rbx), %rdi
        movq    16(%rbx), %rsi
        callq   pa_rlist
        movq    24(%rbx), %rdi
        movq    32(%rbx), %rsi
        callq   pa_rlist
        movq    80(%rbx), %rax
        cmpq    1072(%r14), %rax
        jae     cl_reject
        movq    1024(%r14), %rcx
        movl    (%rcx,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 80(%rbx)
        movq    112(%rbx), %rax
        cmpq    1072(%r14), %rax
        jae     cl_reject
        movq    1040(%r14), %rcx
        movl    (%rcx,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 112(%rbx)
        addq    $160, %rbx
        subq    $1, %rbp
        jmp     pa_ind_res__ty
pa_ind_res__ct0:
        movq    32(%r12), %rbx
        movq    40(%r12), %rbp
        movq    1072(%r14), %rdx
        movq    1024(%r14), %rsi
        movq    1072(%r14), %r8
        movq    1040(%r14), %r9
pa_ind_res__ct:
        testq   %rbp, %rbp
        je      pa_ind_res__rc0
        movq    64(%rbx), %rax
        orq     56(%rbx), %rax
        testb   $1, 0(%rbx)
        je      pa_ind_res__ctb
        orq     8(%rbx), %rax
pa_ind_res__ctb:
        shrq    $32, %rax
        jne     cl_decline
        testb   $2, 0(%rbx)
        je      pa_ind_res__ctn
        movq    16(%rbx), %rax
        cmpq    %rdx, %rax
        jae     cl_reject
        movl    (%rsi,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 16(%rbx)
pa_ind_res__ctn:
        movq    48(%rbx), %rax
        cmpq    %rdx, %rax
        jae     cl_reject
        movl    (%rsi,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 48(%rbx)
        movq    72(%rbx), %rax
        cmpq    %r8, %rax
        jae     cl_reject
        movl    (%r9,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 72(%rbx)
        addq    $80, %rbx
        subq    $1, %rbp
        jmp     pa_ind_res__ct
pa_ind_res__rc0:
        movq    48(%r12), %rbx
        movq    56(%r12), %rbp
pa_ind_res__rc:
        testq   %rbp, %rbp
        je      pa_ind_res__done
        movq    88(%rbx), %rax
        orq     80(%rbx), %rax
        orq     72(%rbx), %rax
        orq     64(%rbx), %rax
        shrq    $32, %rax
        jne     cl_decline
        movq    8(%rbx), %rdi
        movq    16(%rbx), %rsi
        callq   pa_rlist
        movq    1072(%r14), %r10
        movq    1024(%r14), %r11
        movq    1072(%r14), %r8
        movq    1040(%r14), %r9
        movq    56(%rbx), %rax
        cmpq    %r10, %rax
        jae     cl_reject
        movl    (%r11,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 56(%rbx)
        movq    112(%rbx), %rax
        cmpq    %r8, %rax
        jae     cl_reject
        movl    (%r9,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 112(%rbx)
        movq    96(%rbx), %rdx
        movq    104(%rbx), %rsi
pa_ind_res__ru:
        testq   %rsi, %rsi
        je      pa_ind_res__rcn
        movq    16(%rdx), %rax
        shrq    $32, %rax
        jne     cl_decline
        movq    8(%rdx), %rax
        cmpq    %r10, %rax
        jae     cl_reject
        movl    (%r11,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 8(%rdx)
        movq    24(%rdx), %rax
        cmpq    %r8, %rax
        jae     cl_reject
        movl    (%r9,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, 24(%rdx)
        addq    $32, %rdx
        subq    $1, %rsi
        jmp     pa_ind_res__ru
pa_ind_res__rcn:
        addq    $120, %rbx
        subq    $1, %rbp
        jmp     pa_ind_res__rc
pa_ind_res__done:
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pa_ind_res, .-pa_ind_res
