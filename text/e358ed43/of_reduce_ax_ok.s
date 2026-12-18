# @function of_reduce_ax_ok

        .text
        .globl  of_reduce_ax_ok
        .type   of_reduce_ax_ok, @function
of_reduce_ax_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        subq    $8, %rsp
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movl    8192(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      of_reduce_ax_ok__no
        cmpl    8428(%r14), %ebx
        je      of_reduce_ax_ok__nat
        leaq    14208(%r14), %r13
        movl    8360(%r14), %edi
        leaq    13696(%r14), %rsi
        movl    $4, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      of_reduce_ax_ok__no
        movl    8424(%r14), %edi
        leaq    13952(%r14), %rsi
        jmp     of_reduce_ax_ok__stored
of_reduce_ax_ok__nat:
        leaq    14080(%r14), %r13
        movl    8204(%r14), %edi
        leaq    9088(%r14), %rsi
        movl    $4, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      of_reduce_ax_ok__no
        movl    8420(%r14), %edi
        leaq    13824(%r14), %rsi

of_reduce_ax_ok__stored:
        movl    $1, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      of_reduce_ax_ok__no
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        movq    %r13, %rcx
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     pin_cv_ok
of_reduce_ax_ok__no:
        xorl    %eax, %eax
        addq    $8, %rsp
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   of_reduce_ax_ok, .-of_reduce_ax_ok
