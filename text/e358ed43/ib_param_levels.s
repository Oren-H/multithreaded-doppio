# @function ib_param_levels

        .text
        .globl  ib_param_levels
        .type   ib_param_levels, @function
ib_param_levels:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        movl    (%rdi), %r12d
        leaq    15(,%r12,4), %rcx
        andq    $-16, %rcx
ib_param_levels__room:
        movq    %rsp, %rax
        subq    56(%r14), %rax
        jb      cl_exhausted
        cmpq    %rcx, %rax
        jb      cl_exhausted
        subq    %rcx, %rsp
        xorl    %r13d, %r13d
ib_param_levels__loop:
        cmpq    %r12, %r13
        je      ib_param_levels__list
        movl    4(%rbx,%r13,4), %edi
        callq   st_mk_lparam
        movl    %eax, (%rsp,%r13,4)
        addq    $1, %r13
        jmp     ib_param_levels__loop
ib_param_levels__list:
        movq    %rsp, %rdi
        movq    %r12, %rsi
        callq   st_mk_llist
        leaq    15(,%r12,4), %rcx
        andq    $-16, %rcx
        addq    %rcx, %rsp
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   ib_param_levels, .-ib_param_levels
