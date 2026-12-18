# @function ib_aux_rule_fire

.text
.globl ib_aux_rule_fire
.type ib_aux_rule_fire, @function
ib_aux_rule_fire:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rsi, %rbp
    movl 4(%rdi), %r12d
    movl 8(%rdi), %eax
    movq %rax, 0(%rsp)
    movq 24(%rdi), %rbx
    movq 8(%r15,%r12,4), %rcx
    leaq 1(%rcx), %rdx
    andq $-2, %rdx
    leaq 2(%rax), %rdi
    andq $-2, %rdi
    addq %rdx, %rdi
    leaq 8(,%rdi,4), %rdi
    callq ib_alloc
    movq %r12, %rdx
    movq %rax, %r12
    movq 8(%r15,%rdx,4), %rcx
    movq %rcx, %rsi
    shlq $32, %rsi
    orq $1, %rsi
    movq %rsi, 0(%rax)
    leaq 16(%r15,%rdx,4), %rdx
    leaq 8(%rax), %r8
ib_aux_rule_fire__lev:
    testq %rcx, %rcx
    je ib_aux_rule_fire__levend
    movl 0(%rdx), %eax
    movl %eax, 0(%r8)
    addq $4, %rdx
    addq $4, %r8
    subq $1, %rcx
    jmp ib_aux_rule_fire__lev
ib_aux_rule_fire__levend:
    testq $4, %r8
    je ib_aux_rule_fire__levpad
    movl $0, 0(%r8)
    addq $4, %r8
ib_aux_rule_fire__levpad:
    movq 0(%rsp), %rax
    movl %eax, 0(%r8)
    leaq 4(%r8), %r13
ib_aux_rule_fire__pin:
    cmpq $0, 0(%rsp)
    je ib_aux_rule_fire__pinend
    movl 0(%rbx), %edi
    xorl %esi, %esi
    movq %rbp, %rdx
    xorl %ecx, %ecx
    callq abs_range
    movl %eax, 0(%r13)
    addq $4, %rbx
    addq $4, %r13
    subq $1, 0(%rsp)
    jmp ib_aux_rule_fire__pin
ib_aux_rule_fire__pinend:
    testq $4, %r13
    je ib_aux_rule_fire__done
    movl $0, 0(%r13)
ib_aux_rule_fire__done:
    movq %r12, %rax
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_aux_rule_fire, .-ib_aux_rule_fire
