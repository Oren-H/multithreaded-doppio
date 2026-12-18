# @function ib_target_params_defeq

.text
.globl ib_target_params_defeq
.type ib_target_params_defeq, @function
ib_target_params_defeq:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rdi, %r12
    movq %rdx, %rbx
    movq %rsi, 40(%rsp)
    movq %rcx, 48(%rsp)
    movq %r8, 56(%rsp)
    movq $3, 0(%rsp)
    movq 48(%rbx), %rax
    movq %rax, 8(%rsp)
    movl 20(%rbx), %eax
    movq %rax, 16(%rsp)
    movq $0, 24(%rsp)
    movq $0, 32(%rsp)
    movl 0(%r12), %ecx
    addq %rcx, %rax
    movq %rax, 72(%rsp)
    movl 8(%rbx), %r13d
    cmpq %r8, %r13
    jbe ib_target_params_defeq__min
    movq %r8, %r13
ib_target_params_defeq__min:
    xorl %ebp, %ebp
ib_target_params_defeq__loop:
    cmpq %r13, %rbp
    je ib_target_params_defeq__end
    movq 24(%rbx), %rax
    movl 0(%rax,%rbp,4), %edx
    xorl %edi, %edi
    movl $4294967295, %esi
    callq has_loose_bvar_in
    testl %eax, %eax
    jne ib_target_params_defeq__false
ib_target_params_defeq__c1:
    movq 48(%rsp), %rax
    movl 0(%rax,%rbp,4), %edx
    xorl %edi, %edi
    movl $4294967295, %esi
    callq has_loose_bvar_in
    testl %eax, %eax
    jne ib_target_params_defeq__false
ib_target_params_defeq__c2:
    movq 24(%rbx), %rax
    movl 0(%rax,%rbp,4), %edi
    callq ib_fvar_range
    cmpq 16(%rsp), %rax
    ja ib_target_params_defeq__false
ib_target_params_defeq__c3:
    movq 48(%rsp), %rax
    movl 0(%rax,%rbp,4), %edi
    callq ib_fvar_range
    cmpq 16(%rsp), %rax
    ja ib_target_params_defeq__false
ib_target_params_defeq__c4:
    movq 24(%rbx), %rax
    movl 0(%rax,%rbp,4), %esi
    movq %rsp, %rdi
    callq ib_replace_fvars
    movl %eax, %edi
    movq %r12, %rsi
    movq 40(%rsp), %rdx
    movl 0(%r12), %ecx
    callq ib_target_abs
ib_target_params_defeq__c5:
    movq %rax, 64(%rsp)
    movq 48(%rsp), %rax
    movl 0(%rax,%rbp,4), %esi
    movq %rsp, %rdi
    callq ib_replace_fvars
    movl %eax, %edi
    movq %r12, %rsi
    movq 40(%rsp), %rdx
    movl 0(%r12), %ecx
    callq ib_target_abs
ib_target_params_defeq__c6:
    movl %eax, %eax
    cmpq 64(%rsp), %rax
    je ib_target_params_defeq__next
ib_target_params_defeq__c7:
    movq %rax, 80(%rsp)
    movl 64(%rsp), %edi
    xorl %esi, %esi
    movq 72(%rsp), %rdx
    callq infer
    movl 80(%rsp), %edi
    xorl %esi, %esi
    movq 72(%rsp), %rdx
    callq infer
ib_target_params_defeq__c8:
    movl 64(%rsp), %edi
    movl 80(%rsp), %esi
    movq 72(%rsp), %rdx
    callq defeq
    testl %eax, %eax
    je ib_target_params_defeq__false
ib_target_params_defeq__next:
    addq $1, %rbp
    jmp ib_target_params_defeq__loop
ib_target_params_defeq__end:
    xorl %eax, %eax
    movl 8(%rbx), %ecx
    cmpq 56(%rsp), %rcx
    sete %al
    jmp ib_target_params_defeq__ret
ib_target_params_defeq__false:
    xorl %eax, %eax
ib_target_params_defeq__ret:
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_target_params_defeq, .-ib_target_params_defeq
