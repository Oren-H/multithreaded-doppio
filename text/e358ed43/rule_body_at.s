# @function rule_body_at

.text
.globl rule_body_at
.type rule_body_at, @function
rule_body_at:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    movl %esi, %ebp
    movl %edx, %r12d
    callq rule_get
    testl %eax, %eax
    jne rule_body_at__done
    movl %ebx, %edi
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    cmpb $6, 0(%rax)
    jne cl_exhausted
    movl 32(%rax), %ecx
    testl %ecx, %ecx
    je cl_exhausted
    movl 36(%rax), %esi
    leaq (%rdx,%rsi,8), %rsi
rule_body_at__scan:
    cmpl %ebp, 0(%rsi)
    je rule_body_at__found
    addq $16, %rsi
    subl $1, %ecx
    jne rule_body_at__scan
    jmp cl_exhausted
rule_body_at__found:
    movl 4(%rsi), %r8d
    movl 28(%rax), %r9d
    addq %r9, %r8
    movl 8(%rsi), %ecx
    testq %r8, %r8
    je rule_body_at__walked
rule_body_at__lam:
    cmpb $6, (%r15,%rcx,4)
    jne rule_body_at__walked
    movl 8(%r15,%rcx,4), %ecx
    subq $1, %r8
    jne rule_body_at__lam
rule_body_at__walked:
    movl 12(%rax), %esi
    leaq (%rdx,%rsi,8), %rdi
    movl (%rdi), %r8d
    addq $4, %rdi
    movq 8(%r15,%r12,4), %rdx
    leaq 16(%r15,%r12,4), %rsi
    cmpq %r8, %rdx
    jbe rule_body_at__m
    movq %r8, %rdx
rule_body_at__m:
    callq inst_lparams
    movl %ebx, %edi
    movl %eax, %ebx
    movl %ebp, %esi
    movl %r12d, %edx
    movl %eax, %ecx
    callq rule_put
    movl %ebx, %eax
rule_body_at__done:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size rule_body_at, .-rule_body_at
