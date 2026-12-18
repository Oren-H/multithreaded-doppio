# @function pa_ind_build

        .text
        .globl  pa_ind_build
        .type   pa_ind_build, @function
pa_ind_build:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %r13
        movq    24(%r13), %rax
        orq     40(%r13), %rax
        orq     56(%r13), %rax
        shrq    $16, %rax
        jne     cl_decline
        xorl    %eax, %eax
        movq    48(%r13), %rcx
        movq    56(%r13), %rdx
pa_ind_build__sum:
        testq   %rdx, %rdx
        je      pa_ind_build__room
        movq    104(%rcx), %rsi
        movq    %rsi, %rdi
        shrq    $32, %rdi
        jne     cl_decline
        addq    %rsi, %rax
        addq    $120, %rcx
        subq    $1, %rdx
        jmp     pa_ind_build__sum
pa_ind_build__room:
        movq    24(%r13), %rcx
        addq    40(%r13), %rcx
        addq    56(%r13), %rcx
        leaq    (%rax,%rcx,2), %rax
        leaq    1(%rax,%rax), %rax
        movq    1120(%r14), %rcx
        movq    %rcx, (%rsp)
        addq    %rcx, %rax
        cmpq    1128(%r14), %rax
        ja      cl_exhausted
        movq    %rax, 1120(%r14)
        movq    1112(%r14), %rax
        leaq    (%rax,%rcx,8), %r12
        movq    40(%r13), %rax
        shlq    $16, %rax
        movq    56(%r13), %rcx
        shlq    $32, %rcx
        orq     %rcx, %rax
        orq     24(%r13), %rax
        movq    %rax, (%r12)
        addq    $8, %r12
        movq    16(%r13), %rbx
        movq    24(%r13), %rbp
pa_ind_build__ty:
        testq   %rbp, %rbp
        je      pa_ind_build__ct0
        movq    64(%rbx), %rdi
        movq    72(%rbx), %rsi
        callq   pa_lps
        shlq    $32, %rax
        orq     80(%rbx), %rax
        movq    %rax, 8(%r12)
        movq    112(%rbx), %rax
        movq    %rax, 16(%r12)
        movq    $0, 24(%r12)
        movl    $1, %eax
        movq    0(%rbx), %rcx
        andl    $63488, %ecx
        cmpl    $63488, %ecx
        jne     pa_ind_build__tyw0
        orq     $256, %rax
        imulq   $512, 120(%rbx), %rcx
        orq     %rcx, %rax
        imulq   $1024, 128(%rbx), %rcx
        orq     %rcx, %rax
        imulq   $2048, 136(%rbx), %rcx
        orq     %rcx, %rax
        imulq   $4096, 144(%rbx), %rcx
        orq     %rcx, %rax
        imulq   $8192, 152(%rbx), %rcx
        orq     %rcx, %rax
pa_ind_build__tyw0:
        movq    %rax, (%r12)
        addq    $32, %r12
        addq    $160, %rbx
        subq    $1, %rbp
        jmp     pa_ind_build__ty
pa_ind_build__ct0:
        movq    824(%r14), %rbx
        movq    40(%r13), %rbp
pa_ind_build__ct:
        testq   %rbp, %rbp
        je      pa_ind_build__rc0
        movq    0(%rbx), %rcx
        movq    32(%rcx), %rdi
        movq    40(%rcx), %rsi
        callq   pa_lps
        movq    0(%rbx), %rcx
        shlq    $32, %rax
        orq     48(%rcx), %rax
        movq    %rax, 8(%r12)
        movq    8(%rbx), %rax
        imulq   $160, %rax, %rax
        addq    16(%r13), %rax
        movq    80(%rax), %rax
        shlq    $32, %rax
        orq     72(%rcx), %rax
        movq    %rax, 16(%r12)
        movq    56(%rcx), %rax
        shlq    $32, %rax
        orq     64(%rcx), %rax
        movq    %rax, 24(%r12)
        movq    $2, (%r12)
        addq    $32, %r12
        addq    $16, %rbx
        subq    $1, %rbp
        jmp     pa_ind_build__ct
pa_ind_build__rc0:
        movq    48(%r13), %rbx
        movq    56(%r13), %rbp
pa_ind_build__rc:
        testq   %rbp, %rbp
        je      pa_ind_build__decl
        movq    88(%rbx), %rax
        addq    80(%rbx), %rax
        addq    72(%rbx), %rax
        movq    %rax, %rcx
        addq    64(%rbx), %rcx
        movq    %rcx, %rdx
        shrq    $32, %rdx
        jne     cl_decline
        shlq    $32, %rax
        orq     %rcx, %rax
        movq    %rax, 24(%r12)
        movq    40(%rbx), %rdi
        movq    48(%rbx), %rsi
        callq   pa_lps
        shlq    $32, %rax
        orq     56(%rbx), %rax
        movq    %rax, 8(%r12)
        movq    104(%rbx), %rsi
        movq    %rsi, %rax
        shlq    $32, %rax
        orq     112(%rbx), %rax
        movq    %rax, 16(%r12)
        imulq   $256, 32(%rbx), %rax
        orq     $3, %rax
        movq    %rax, (%r12)
        addq    $32, %r12
        movq    96(%rbx), %rdx
pa_ind_build__ru:
        testq   %rsi, %rsi
        je      pa_ind_build__rcn
        movq    16(%rdx), %rax
        shlq    $32, %rax
        orq     8(%rdx), %rax
        movq    %rax, (%r12)
        movq    24(%rdx), %rax
        movq    %rax, 8(%r12)
        addq    $16, %r12
        addq    $32, %rdx
        subq    $1, %rsi
        jmp     pa_ind_build__ru
pa_ind_build__rcn:
        addq    $120, %rbx
        subq    $1, %rbp
        jmp     pa_ind_build__rc
pa_ind_build__decl:
        cmpq    $0, 24(%r13)
        je      pa_ind_build__empty
        movq    16(%r13), %rax
        movq    104(%rax), %rdi
        movq    (%rsp), %rcx
        movq    1112(%r14), %rdx
        movq    16(%rdx,%rcx,8), %rsi
        jmp     pa_ind_build__push
pa_ind_build__empty:
        xorl    %esi, %esi
        callq   pa_lps
        movq    %rax, %rsi
        shlq    $32, %rsi
        movq    1024(%r14), %rax
        movl    (%rax), %eax
        orq     %rax, %rsi
        xorl    %edi, %edi
        movq    (%rsp), %rcx
pa_ind_build__push:
        shlq    $32, %rdi
        orq     $6, %rdi
        xorl    %edx, %edx
        callq   pa_push
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pa_ind_build, .-pa_ind_build
