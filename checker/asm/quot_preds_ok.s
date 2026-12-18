# @function quot_preds_ok

        .text
        .globl  quot_preds_ok
        .type   quot_preds_ok, @function
quot_preds_ok:
        cmpq    $4, %rdi
        ja      cl_exhausted
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movl    8192(%r14), %edi
        callq   env_find
        xorl    %ebp, %ebp
        testq   %rax, %rax
        setne   %bpl
        movl    8236(%r14), %edi
        callq   env_find
        xorl    %r12d, %r12d
        testq   %rax, %rax
        setne   %r12b
        movl    8240(%r14), %edi
        callq   env_find
        xorl    %ecx, %ecx
        testq   %rax, %rax
        setne   %cl
        movl    %ecx, %eax
        testq   %rbx, %rbx
        je      quot_preds_ok__type
        cmpq    $1, %rbx
        je      quot_preds_ok__ctor
        cmpq    $3, %rbx
        je      quot_preds_ok__ind

        andl    %ebp, %eax
        andl    %r12d, %eax
        jmp     quot_preds_ok__out
quot_preds_ok__type:
        movl    %ebp, %eax
        jmp     quot_preds_ok__out
quot_preds_ok__ctor:
        movl    %r12d, %eax
        jmp     quot_preds_ok__out
quot_preds_ok__ind:
        andl    %r12d, %eax
quot_preds_ok__out:
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   quot_preds_ok, .-quot_preds_ok
