# @function ib_class_rules_ok ib_class_rules_of ib_class_rule_check

.text
.globl ib_class_rules_ok
.type ib_class_rules_ok, @function
ib_class_rules_ok:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, 0(%rsp)
    movq %rdx, 8(%rsp)
    movq %rcx, 16(%rsp)
    movl 8(%rsi), %r13d
    movq 32(%rdi), %rax
    movq 16(%rax), %r12
    imulq $32, %r13, %rdi
    addq $8, %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq %r13, 0(%rax)
    leaq 8(%rax), %rbp
    xorl %ebx, %ebx
ib_class_rules_ok__loop:
    cmpq %r13, %rbx
    je ib_class_rules_ok__done
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq %rbx, %rdx
    movl 0(%r12), %ecx
    movq 16(%rsp), %r8
    movq %r13, %r9
    callq ib_class_rules_of
    movl 0(%r12), %ecx
    movq 0(%rsp), %rdx
    movq 16(%rdx), %rdx
    imulq $64, %rcx, %rcx
    addq %rdx, %rcx
    imulq $16, %rbx, %rdx
    addq 8(%rsp), %rdx
    movl 0(%rdx), %esi
    movl 4(%rdx), %edi
    movq 8(%rdx), %r8
    movl %esi, 0(%rbp)
    movl %edi, 4(%rbp)
    movq %r8, 8(%rbp)
    movq %rcx, 16(%rbp)
    movq %rax, 24(%rbp)
    addq $1, %rbx
    addq $32, %rbp
    addq $4, %r12
    jmp ib_class_rules_ok__loop
ib_class_rules_ok__done:
    movq 24(%rsp), %rax
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_rules_ok, .-ib_class_rules_ok
.globl ib_class_rules_of
.type ib_class_rules_of, @function
ib_class_rules_of:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $56, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rcx, 16(%rsp)
    movq %r8, 24(%rsp)
    movq %r9, 32(%rsp)
    imulq $16, %rdx, %r13
    addq %rsi, %r13
    movq 40(%rdi), %rax
    movq 0(%rax,%rcx,8), %rbx
    movq 0(%rbx), %rbp
    addq $8, %rbx
    leaq 0(,%rbp,4), %rdi
    callq ib_alloc
    movq %rax, 40(%rsp)
    movq %rax, %r12
ib_class_rules_of__loop:
    testq %rbp, %rbp
    je ib_class_rules_of__done
    movq 8(%r13), %rdi
    callq ib_param_levels
    movq 0(%rsp), %rdi
    movq 24(%rsp), %rsi
    movq 32(%rsp), %rdx
    movl %eax, %ecx
    movq 16(%rsp), %r8
    movq %rbx, %r9
    callq ib_class_gen_rule
    testq %rax, %rax
    je cl_reject
    movl %eax, 0(%r12)
    movq 0(%rsp), %rcx
    movl 0(%rcx), %esi
    movq 32(%rcx), %rcx
    movl 0(%rcx), %ecx
    addq %rcx, %rsi
    movl 4(%rbx), %ecx
    addq %rcx, %rsi
    movl %eax, %edx
    movq %r13, %rdi
    movq 24(%rsp), %rcx
    movq 32(%rsp), %r8
    callq ib_class_rule_check
    addq $24, %rbx
    addq $4, %r12
    subq $1, %rbp
    jmp ib_class_rules_of__loop
ib_class_rules_of__done:
    movq 40(%rsp), %rax
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_rules_of, .-ib_class_rules_of
.globl ib_class_rule_check
.type ib_class_rule_check, @function
ib_class_rule_check:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edx, %ebx
    movq %rdi, %rbp
    movq %rcx, %r12
    movq %r8, %r13
    movq %rsi, 0(%rsp)
    movl 0(%r15,%rbx,4), %eax
    testl $4294901760, %eax
    jne ib_class_rule_check__range
ib_class_rule_check__fv:
    testl $256, %eax
    jne cl_exhausted
    movq 8(%rbp), %rdi
    movl %ebx, %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_exhausted
    movl %ebx, %edi
    callq consts_resolve
    testl %eax, %eax
    je ib_class_rule_check__unres
    movl %ebx, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    callq infer
    movq 0(%rsp), %rdi
    movl %ebx, %esi
    callq ib_strip_lams
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, %rbp
ib_class_rule_check__dloop:
    movq 0(%rsp), %rax
    testq %rax, %rax
    je ib_class_rule_check__ret
    movl 0(%rbp), %edi
    callq consts_resolve
    testl %eax, %eax
    je ib_class_rule_check__unres
    movq %r12, %rdi
    movq %r13, %rsi
    movl 0(%rbp), %edx
    callq ib_mentions_any
    testl %eax, %eax
    jne ib_class_rule_check__unres
    addq $4, %rbp
    movq 0(%rsp), %rax
    subq $1, %rax
    movq %rax, 0(%rsp)
    jmp ib_class_rule_check__dloop
ib_class_rule_check__ret:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_class_rule_check__range:
    andl $4294901760, %eax
    cmpl $4294901760, %eax
    jne cl_exhausted
    xorl %edi, %edi
    movl $-1, %esi
    movl %ebx, %edx
    callq has_loose_bvar_in
    testl %eax, %eax
    jne cl_exhausted
    movl 0(%r15,%rbx,4), %eax
    jmp ib_class_rule_check__fv
ib_class_rule_check__unres:
    leaq 8288(%r14), %rdi
    movl $1, %esi
    movl %ebx, %edx
    callq ib_mentions_any
    testl %eax, %eax
    jne cl_decline
    jmp cl_reject
.size ib_class_rule_check, .-ib_class_rule_check
