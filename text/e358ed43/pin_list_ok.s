# @function pin_list_ok pin_link_ok blk_member

        .text
        .globl  pin_list_ok
        .type   pin_list_ok, @function
pin_list_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $88, %rsp
        movq    %rdi, 24(%rsp)
        movq    %rsi, 32(%rsp)
        movq    %rdx, 40(%rsp)
        movq    (%rdi), %rax
        movzwl  %ax, %ecx
        movq    %rcx, 48(%rsp)
        movq    %rax, %r8
        shrq    $16, %r8
        movzwl  %r8w, %r8d
        addq    %rcx, %r8
        movq    %r8, 56(%rsp)
        shrq    $32, %rax
        movzwl  %ax, %eax
        addq    %r8, %rax
        cmpq    %rdx, %rax
        jne     pin_list_ok__no
        leaq    8(%rdi), %rbx
        movq    %rsi, %r12
        xorl    %ebp, %ebp

pin_list_ok__m:
        cmpq    40(%rsp), %rbp
        je      pin_list_ok__links
        movl    $1, %eax
        cmpq    48(%rsp), %rbp
        jb      pin_list_ok__cls
        movl    $2, %eax
        cmpq    56(%rsp), %rbp
        jb      pin_list_ok__cls
        movl    $3, %eax
pin_list_ok__cls:
        cmpl    0(%r12), %eax
        jne     pin_list_ok__no
        movl    8(%rbx), %ecx
        cmpl    4(%r12), %ecx
        jne     pin_list_ok__no
        movl    12(%rbx), %ecx
        movq    1112(%r14), %r13
        leaq    (%r13,%rcx,8), %r13
        movl    (%r13), %ecx
        cmpl    12(%r12), %ecx
        jne     pin_list_ok__no
        leaq    4(%r13), %rdi
        movq    %rcx, %rsi
        callq   lps_nodup
        testl   %eax, %eax
        je      pin_list_ok__no
        movl    (%r13), %eax
        movq    %rax, (%rsp)
        leaq    16(%r12), %rax
        movq    %rax, 8(%rsp)
        leaq    4(%r13), %rax
        movq    %rax, 16(%rsp)
        movl    16(%rbx), %edi
        movl    8(%r12), %esi
        movq    %rsp, %rdx
        callq   pin_eqe
        testl   %eax, %eax
        je      pin_list_ok__no
        movl    0(%r12), %eax
        cmpl    $2, %eax
        je      pin_list_ok__ctor
        cmpl    $3, %eax
        je      pin_list_ok__rec
        jmp     pin_list_ok__next
pin_list_ok__ctor:
        movl    24(%rbx), %eax
        cmpl    24(%r12), %eax
        jne     pin_list_ok__no
        movl    28(%rbx), %eax
        cmpl    28(%r12), %eax
        jne     pin_list_ok__no
        movl    20(%rbx), %eax
        cmpl    32(%r12), %eax
        jne     pin_list_ok__no
        jmp     pin_list_ok__next
pin_list_ok__rec:
        movl    24(%rbx), %eax
        cmpl    24(%r12), %eax
        jne     pin_list_ok__no
        movl    28(%rbx), %eax
        cmpl    28(%r12), %eax
        jne     pin_list_ok__no
        xorl    %eax, %eax
        testl   $256, (%rbx)
        setne   %al
        cmpl    32(%r12), %eax
        jne     pin_list_ok__no
        movl    20(%rbx), %eax
        cmpl    36(%r12), %eax
        jne     pin_list_ok__no
        movq    $0, 64(%rsp)
pin_list_ok__rl:
        movq    64(%rsp), %rax
        movl    20(%rbx), %ecx
        cmpq    %rcx, %rax
        je      pin_list_ok__rlend
        movq    %rax, %rcx
        shlq    $4, %rcx
        leaq    32(%rbx,%rcx), %rcx
        imulq   $32, %rax, %rdx
        leaq    40(%r12,%rdx), %rdx
        movl    (%rcx), %eax
        cmpl    0(%rdx), %eax
        jne     pin_list_ok__no
        movl    4(%rcx), %eax
        cmpl    4(%rdx), %eax
        jne     pin_list_ok__no
        cmpl    $0, 8(%rdx)
        jne     pin_list_ok__no
        movl    8(%rcx), %edi
        movl    20(%rdx), %esi
        movq    %rsp, %rdx
        callq   pin_eqe
        testl   %eax, %eax
        je      pin_list_ok__no
        addq    $1, 64(%rsp)
        jmp     pin_list_ok__rl
pin_list_ok__rlend:
        movl    20(%rbx), %eax
        shlq    $4, %rax
        addq    %rax, %rbx
pin_list_ok__next:
        addq    $32, %rbx
        addq    $128, %r12
        addq    $1, %rbp
        jmp     pin_list_ok__m

pin_list_ok__links:
        cmpq    $0, 40(%rsp)
        je      pin_list_ok__yes
        movq    24(%rsp), %rdi
        leaq    8(%rdi), %rbx
        movl    12(%rbx), %ecx
        movq    1112(%r14), %rax
        leaq    (%rax,%rcx,8), %rax
        movq    %rax, 72(%rsp)
        movq    32(%rsp), %r12
        xorl    %ebp, %ebp
pin_list_ok__l:
        cmpq    40(%rsp), %rbp
        je      pin_list_ok__yes
        cmpq    48(%rsp), %rbp
        jb      pin_list_ok__lnext
        cmpq    56(%rsp), %rbp
        jb      pin_list_ok__lctor
        movq    $0, 64(%rsp)
pin_list_ok__lr:
        movq    64(%rsp), %rax
        cmpl    36(%r12), %eax
        je      pin_list_ok__lrend
        imulq   $32, %rax, %rdx
        leaq    40(%r12,%rdx), %rdx
        movl    0(%rdx), %edi
        movq    32(%rsp), %rsi
        xorl    %ecx, %ecx
pin_list_ok__lt:
        cmpq    40(%rsp), %rcx
        je      pin_list_ok__no
        imulq   $128, %rcx, %rax
        cmpl    4(%rsi,%rax), %edi
        je      pin_list_ok__ltfound
        addq    $1, %rcx
        jmp     pin_list_ok__lt
pin_list_ok__ltfound:
        movq    %rcx, 80(%rsp)
        movq    24(%rsp), %rdi
        movq    %rcx, %rsi
        callq   blk_member
        movl    12(%rax), %ecx
        movq    1112(%r14), %rdx
        leaq    (%rdx,%rcx,8), %rdi
        movl    12(%rbx), %ecx
        leaq    (%rdx,%rcx,8), %rsi
        movq    80(%rsp), %rcx
        imulq   $128, %rcx, %rcx
        addq    32(%rsp), %rcx
        movq    %r12, %rdx
        callq   pin_link_ok
        testl   %eax, %eax
        je      pin_list_ok__no
        addq    $1, 64(%rsp)
        jmp     pin_list_ok__lr
pin_list_ok__lrend:
        movl    20(%rbx), %eax
        shlq    $4, %rax
        addq    %rax, %rbx
        jmp     pin_list_ok__lnext
pin_list_ok__lctor:
        movl    12(%rbx), %ecx
        movq    1112(%r14), %rdx
        leaq    (%rdx,%rcx,8), %rax
        movl    (%rax), %esi
        leaq    4(%rax), %rdi
        movq    72(%rsp), %r8
        movl    (%r8), %ecx
        leaq    4(%r8), %rdx
        callq   lps_eq
        testl   %eax, %eax
        je      pin_list_ok__no
pin_list_ok__lnext:
        addq    $32, %rbx
        addq    $128, %r12
        addq    $1, %rbp
        jmp     pin_list_ok__l
pin_list_ok__yes:
        movl    $1, %eax
        jmp     pin_list_ok__out
pin_list_ok__no:
        xorl    %eax, %eax
pin_list_ok__out:
        addq    $88, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   pin_list_ok, .-pin_list_ok

        .globl  pin_link_ok
        .type   pin_link_ok, @function
pin_link_ok:
        movl    (%rdi), %eax
        cmpl    12(%rcx), %eax
        jne     pin_link_ok__no
        movl    12(%rdx), %r8d
        movl    (%rsi), %r9d
        cmpq    %r8, %r9
        cmovbq  %r9, %r8
        xorl    %r10d, %r10d
pin_link_ok__i:
        cmpq    %rax, %r10
        je      pin_link_ok__yes
        movl    16(%rcx,%r10,4), %r11d
        xorl    %r9d, %r9d
pin_link_ok__s:
        cmpq    %r8, %r9
        je      pin_link_ok__snone
        cmpl    16(%rdx,%r9,4), %r11d
        je      pin_link_ok__sfound
        addq    $1, %r9
        jmp     pin_link_ok__s
pin_link_ok__sfound:
        movl    4(%rsi,%r9,4), %r11d
pin_link_ok__snone:
        cmpl    4(%rdi,%r10,4), %r11d
        jne     pin_link_ok__no
        addq    $1, %r10
        jmp     pin_link_ok__i
pin_link_ok__yes:
        movl    $1, %eax
        retq
pin_link_ok__no:
        xorl    %eax, %eax
        retq
        .size   pin_link_ok, .-pin_link_ok

        .globl  blk_member
        .type   blk_member, @function
blk_member:
        movq    (%rdi), %rax
        movzwl  %ax, %ecx
        shrq    $16, %rax
        movzwl  %ax, %eax
        addq    %rax, %rcx
        leaq    8(%rdi), %rax
        xorl    %edx, %edx
blk_member__l:
        cmpq    %rsi, %rdx
        je      blk_member__done
        cmpq    %rcx, %rdx
        jb      blk_member__s32
        movl    20(%rax), %r8d
        shlq    $4, %r8
        addq    %r8, %rax
blk_member__s32:
        addq    $32, %rax
        addq    $1, %rdx
        jmp     blk_member__l
blk_member__done:
        retq
        .size   blk_member, .-blk_member
