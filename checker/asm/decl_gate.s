# @function decl_stores_string decl_gate

        .text
        .globl  decl_stores_string
        .type   decl_stores_string, @function
decl_stores_string:
        shlq    $5, %rdi
        addq    1080(%r14), %rdi
        movzbl  (%rdi), %eax
        cmpl    $6, %eax
        je      decl_stores_string__ind
        cmpl    $5, %eax
        je      decl_stores_string__no
        movl    8(%rdi), %eax
        cmpl    8256(%r14), %eax
        je      decl_stores_string__yes
decl_stores_string__no:
        xorl    %eax, %eax
        retq
decl_stores_string__yes:
        movl    $1, %eax
        retq
decl_stores_string__ind:
        movq    24(%rdi), %rax
        movq    1112(%r14), %rcx
        leaq    (%rcx,%rax,8), %rcx
        movq    (%rcx), %rax
        movzwl  %ax, %r8d
        movq    %rax, %rdx
        shrq    $16, %rdx
        movzwl  %dx, %edx
        addq    %rdx, %r8
        shrq    $32, %rax
        movzwl  %ax, %edi
        addq    %r8, %rdi
        addq    $8, %rcx
        xorl    %edx, %edx
decl_stores_string__m:
        cmpq    %rdi, %rdx
        je      decl_stores_string__no
        movl    8(%rcx), %eax
        cmpl    8256(%r14), %eax
        je      decl_stores_string__yes
        cmpq    %r8, %rdx
        jb      decl_stores_string__step
        movl    20(%rcx), %eax
        shlq    $4, %rax
        addq    %rax, %rcx
decl_stores_string__step:
        addq    $32, %rcx
        addq    $1, %rdx
        jmp     decl_stores_string__m
        .size   decl_stores_string, .-decl_stores_string

        .globl  decl_gate
        .type   decl_gate, @function
decl_gate:
        pushq   %rbx
        movl    %edi, %ebx
        movl    %edi, %edi
        callq   decl_stores_string
        testl   %eax, %eax
        jne     decl_gate__str
        movl    %ebx, %edi
        popq    %rbx
        jmp     decl_kind
decl_gate__str:
        callq   str_cert_pin
        movl    %ebx, %edi
        callq   decl_kind
        callq   str_table_ok
        testl   %eax, %eax
        je      cl_decline
        testb   $4, 704(%r14)
        je      cl_decline
        movl    8256(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        movl    8592(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      cl_decline
        popq    %rbx
        retq
        .size   decl_gate, .-decl_gate
