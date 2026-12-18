# @function pa_nstr

        .text
        .globl  pa_nstr
        .type   pa_nstr, @function
pa_nstr:
        movq    1048(%r14), %rax
        cmpq    %rax, %rdi
        jne     cl_decline
        cmpq    1072(%r14), %rdi
        jae     cl_decline
        cmpq    %rax, %rsi
        jae     cl_exhausted
        pushq   %rbx
        movq    1024(%r14), %rax
        movl    (%rax,%rsi,4), %ebx
        movq    %rdx, %rdi
        movq    %rcx, %rsi
        callq   st_intern_str
        movl    %ebx, %edi
        movl    %eax, %esi
        callq   st_mk_nstr
        popq    %rbx
        movq    1048(%r14), %rcx
        movq    1024(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        addq    $1, %rcx
        movq    %rcx, 1048(%r14)
        retq
        .size   pa_nstr, .-pa_nstr
