# @function std_axiom_ok

        .text
        .globl  std_axiom_ok
        .type   std_axiom_ok, @function
std_axiom_ok:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        cmpl    8376(%r14), %ebx
        je      std_axiom_ok__propext
        cmpl    8380(%r14), %ebx
        je      std_axiom_ok__choice
        jmp     std_axiom_ok__no
std_axiom_ok__propext:
        movl    8192(%r14), %edi
        callq   env_find
        testq   %rax, %rax
        je      std_axiom_ok__no
        movl    8384(%r14), %edi
        leaq    12288(%r14), %rsi
        movl    $4, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        movl    8388(%r14), %edi
        leaq    12416(%r14), %rsi
        movl    $5, %edx
        movabsq $8589934594, %rcx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        movl    8392(%r14), %edi
        leaq    12544(%r14), %rsi
        movl    $6, %edx
        movabsq $17179869188, %rcx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        leaq    12672(%r14), %rcx
        jmp     std_axiom_ok__cv
std_axiom_ok__choice:
        movl    8396(%r14), %edi
        leaq    12800(%r14), %rsi
        movl    $4, %edx
        xorl    %ecx, %ecx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        movl    8400(%r14), %edi
        leaq    12928(%r14), %rsi
        movl    $5, %edx
        movabsq $4294967297, %rcx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        movl    8404(%r14), %edi
        leaq    13056(%r14), %rsi
        movl    $6, %edx
        movabsq $12884901891, %rcx
        callq   pin_crec_ok
        testl   %eax, %eax
        je      std_axiom_ok__no
        leaq    13184(%r14), %rcx

std_axiom_ok__cv:
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %r12, %rdx
        popq    %r12
        popq    %rbp
        popq    %rbx
        jmp     pin_cv_ok
std_axiom_ok__no:
        xorl    %eax, %eax
        popq    %r12
        popq    %rbp
        popq    %rbx
        retq
        .size   std_axiom_ok, .-std_axiom_ok
