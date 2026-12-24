# @function pa_nstr

        .text
        .globl  pa_nstr
        .type   pa_nstr, @function
pa_nstr:
        movq    1072(%r14), %rax
        cmpq    %rax, %rdi
        jae     cl_decline
        pushq   %rbx
        pushq   %rdi
        subq    $8, %rsp
        movq    1024(%r14), %r10
        cmpq    %rax, %rsi
        jae     cl_reject
        movl    (%r10,%rsi,4), %ebx
        testl   %ebx, %ebx
        je      cl_reject
        movq    8(%rsp), %rdi
        cmpl    $0, (%r10,%rdi,4)
        jne     cl_reject
        movq    %rdx, %rdi
        movq    %rcx, %rsi
        callq   st_intern_str
        movl    %ebx, %edi
        movl    %eax, %esi
        callq   st_mk_nstr
        addq    $8, %rsp
        popq    %rcx
        popq    %rbx
        movq    1024(%r14), %rdx
        movl    %eax, (%rdx,%rcx,4)
        cmpq    1048(%r14), %rcx
        jne     pa_gap
        addq    $1, 1048(%r14)
        retq
        .size   pa_nstr, .-pa_nstr
