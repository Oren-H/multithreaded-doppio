# @function pa_rlist

        .text
        .globl  pa_rlist
        .type   pa_rlist, @function
pa_rlist:
        movq    1072(%r14), %rdx
        movq    1024(%r14), %r8
        xorl    %ecx, %ecx
pa_rlist__loop:
        cmpq    %rsi, %rcx
        jae     pa_rlist__done
        movq    (%rdi,%rcx,8), %rax
        cmpq    %rdx, %rax
        jae     cl_reject
        movl    (%r8,%rax,4), %eax
        testl   %eax, %eax
        je      cl_reject
        movq    %rax, (%rdi,%rcx,8)
        addq    $1, %rcx
        jmp     pa_rlist__loop
pa_rlist__done:
        retq
        .size   pa_rlist, .-pa_rlist
