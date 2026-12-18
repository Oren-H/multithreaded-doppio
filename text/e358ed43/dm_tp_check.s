# @function dm_tp_check

        .text
        .globl  dm_tp_check
        .type   dm_tp_check, @function
dm_tp_check:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        cmpq    $4, 16(%rbx)
        ja      cl_exhausted
        xorl    %r12d, %r12d
dm_tp_check__loop:
        cmpq    16(%rbx), %r12
        jae     dm_tp_check__yes
        movq    96(%rbx,%r12,8), %r13
        movl    %r13d, %edi
        callq   env_find
        testq   %rax, %rax
        je      dm_tp_check__absent
        movl    16(%rax), %edi
        jmp     dm_tp_check__defeq
dm_tp_check__absent:
        movl    8480(%r14), %edi
dm_tp_check__defeq:
        movq    %r13, %rsi
        shrq    $32, %rsi
        xorl    %edx, %edx
        callq   defeq
        testl   %eax, %eax
        je      dm_tp_check__no
        addl    $1, %r12d
        jmp     dm_tp_check__loop
dm_tp_check__yes:
        movl    $1, %eax
        jmp     dm_tp_check__out
dm_tp_check__no:
        xorl    %eax, %eax
dm_tp_check__out:
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   dm_tp_check, .-dm_tp_check
