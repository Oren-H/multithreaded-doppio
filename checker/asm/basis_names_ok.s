# @function basis_names_ok basis_reserved basis_hit_at

        .text
        .globl  basis_names_ok
        .type   basis_names_ok, @function
basis_names_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    1080(%r14), %rax
        shlq    $5, %rdi
        addq    %rax, %rdi
        movzbl  (%rdi), %eax
        movl    8(%rdi), %ebx
        cmpl    $6, %eax
        je      basis_names_ok__ind
        cmpl    $5, %eax
        je      basis_names_ok__yes
        cmpl    $1, %eax
        je      basis_names_ok__ax
        cmpl    $2, %eax
        je      basis_names_ok__plain
        cmpl    $3, %eax
        je      basis_names_ok__plain
        cmpl    $4, %eax
        je      basis_names_ok__plain
        jmp     cl_exhausted
basis_names_ok__ax:
        cmpl    8252(%r14), %ebx
        je      basis_names_ok__yes
basis_names_ok__plain:
        movl    %ebx, %edi
        callq   basis_reserved
        xorl    $1, %eax
        jmp     basis_names_ok__out
basis_names_ok__ind:
        movq    24(%rdi), %rcx
        movq    1112(%r14), %rbx
        leaq    (%rbx,%rcx,8), %rbx
        movq    %rbx, %rdi
        leaq    8704(%r14), %rsi
        movl    $3, %edx
        callq   basis_hit_at
        testl   %eax, %eax
        jne     basis_names_ok__eq
        movq    %rbx, %rdi
        leaq    9088(%r14), %rsi
        movl    $4, %edx
        callq   basis_hit_at
        testl   %eax, %eax
        jne     basis_names_ok__nat
        movq    %rbx, %rdi
        leaq    9600(%r14), %rsi
        movl    $2, %edx
        callq   basis_hit_at
        testl   %eax, %eax
        jne     basis_names_ok__empty
        movq    %rbx, %rdi
        leaq    9856(%r14), %rsi
        movl    $2, %edx
        callq   basis_hit_at
        testl   %eax, %eax
        jne     basis_names_ok__false

        movq    (%rbx), %rax
        movzwl  %ax, %ebp
        movq    %rax, %rcx
        shrq    $16, %rcx
        movzwl  %cx, %ecx
        addq    %rcx, %rbp
        shrq    $32, %rax
        movzwl  %ax, %eax
        addq    %rbp, %rax
        movq    %rax, (%rsp)
        leaq    8(%rbx), %r12
        xorl    %r13d, %r13d
basis_names_ok__n:
        cmpq    (%rsp), %r13
        je      basis_names_ok__yes
        movl    8(%r12), %edi
        callq   basis_reserved
        testl   %eax, %eax
        jne     basis_names_ok__no
        cmpq    %rbp, %r13
        jb      basis_names_ok__n32
        movl    20(%r12), %eax
        shlq    $4, %rax
        addq    %rax, %r12
basis_names_ok__n32:
        addq    $32, %r12
        addq    $1, %r13
        jmp     basis_names_ok__n
basis_names_ok__eq:
        leaq    8704(%r14), %rsi
        movl    $3, %edx
        jmp     basis_names_ok__pin
basis_names_ok__nat:
        leaq    9088(%r14), %rsi
        movl    $4, %edx
        jmp     basis_names_ok__pin
basis_names_ok__empty:
        leaq    9600(%r14), %rsi
        movl    $2, %edx
        jmp     basis_names_ok__pin
basis_names_ok__false:
        leaq    9856(%r14), %rsi
        movl    $2, %edx
basis_names_ok__pin:
        movq    %rbx, %rdi
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     pin_list_ok
basis_names_ok__yes:
        movl    $1, %eax
        jmp     basis_names_ok__out
basis_names_ok__no:
        xorl    %eax, %eax
basis_names_ok__out:
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   basis_names_ok, .-basis_names_ok

        .globl  basis_hit_at
        .type   basis_hit_at, @function
basis_hit_at:
        movq    (%rdi), %rax
        movzwl  %ax, %r10d
        movq    %rax, %rcx
        shrq    $16, %rcx
        movzwl  %cx, %ecx
        addq    %rcx, %r10
        shrq    $32, %rax
        movzwl  %ax, %eax
        addq    %r10, %rax
        cmpq    %rdx, %rax
        jne     basis_hit_at__no
        leaq    8(%rdi), %r8
        movq    %rsi, %r9
        xorl    %r11d, %r11d
basis_hit_at__m:
        cmpq    %rdx, %r11
        je      basis_hit_at__yes
        movl    8(%r8), %eax
        cmpl    4(%r9), %eax
        jne     basis_hit_at__no
        cmpq    %r10, %r11
        jb      basis_hit_at__m32
        movl    20(%r8), %eax
        shlq    $4, %rax
        addq    %rax, %r8
basis_hit_at__m32:
        addq    $32, %r8
        addq    $128, %r9
        addq    $1, %r11
        jmp     basis_hit_at__m
basis_hit_at__yes:
        movl    $1, %eax
        retq
basis_hit_at__no:
        xorl    %eax, %eax
        retq
        .size   basis_hit_at, .-basis_hit_at

        .globl  basis_reserved
        .type   basis_reserved, @function
basis_reserved:
        cmpl    8192(%r14), %edi
        je      basis_reserved__yes
        cmpl    8196(%r14), %edi
        je      basis_reserved__yes
        cmpl    8200(%r14), %edi
        je      basis_reserved__yes
        cmpl    8204(%r14), %edi
        je      basis_reserved__yes
        cmpl    8208(%r14), %edi
        je      basis_reserved__yes
        cmpl    8212(%r14), %edi
        je      basis_reserved__yes
        cmpl    8216(%r14), %edi
        je      basis_reserved__yes
        cmpl    8220(%r14), %edi
        je      basis_reserved__yes
        cmpl    8224(%r14), %edi
        je      basis_reserved__yes
        cmpl    8228(%r14), %edi
        je      basis_reserved__yes
        cmpl    8232(%r14), %edi
        je      basis_reserved__yes
        cmpl    8236(%r14), %edi
        je      basis_reserved__yes
        cmpl    8240(%r14), %edi
        je      basis_reserved__yes
        cmpl    8244(%r14), %edi
        je      basis_reserved__yes
        cmpl    8248(%r14), %edi
        je      basis_reserved__yes
        cmpl    8252(%r14), %edi
        je      basis_reserved__yes
        xorl    %eax, %eax
        retq
basis_reserved__yes:
        movl    $1, %eax
        retq
        .size   basis_reserved, .-basis_reserved
