# @function dm_tp_guard

        .text
        .globl  dm_tp_guard
        .type   dm_tp_guard, @function
dm_tp_guard:
        pushq   %rbx
        pushq   %r12
        pushq   %r13
        movq    %rdi, %rbx
        cmpq    $4, 16(%rbx)
        ja      cl_exhausted
        xorl    %r12d, %r12d
dm_tp_guard__loop:
        cmpq    16(%rbx), %r12
        jae     dm_tp_guard__yes
        movq    96(%rbx,%r12,8), %r13
        movl    %r13d, %edi
        callq   env_find
        testq   %rax, %rax
        je      dm_tp_guard__no
        movl    16(%rax), %ecx
        testl   $256, (%r15,%rcx,4)
        jne     dm_tp_guard__no
        movq    %r13, %rdi
        shrq    $32, %rdi
        movl    (%r15,%rdi,4), %eax
        movl    %eax, %ecx
        andl    $4294901760, %ecx
        cmpl    $4294901760, %ecx
        je      cl_exhausted
        testl   %ecx, %ecx
        jne     dm_tp_guard__no
        testl   $256, %eax
        jne     dm_tp_guard__no
        callq   consts_resolve
        testl   %eax, %eax
        je      dm_tp_guard__no
        addl    $1, %r12d
        jmp     dm_tp_guard__loop
dm_tp_guard__yes:
        movl    $1, %eax
        jmp     dm_tp_guard__out
dm_tp_guard__no:
        xorl    %eax, %eax
dm_tp_guard__out:
        popq    %r13
        popq    %r12
        popq    %rbx
        retq
        .size   dm_tp_guard, .-dm_tp_guard
