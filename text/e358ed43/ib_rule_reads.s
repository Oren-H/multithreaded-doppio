# @function ib_rule_reads

.text
.globl ib_rule_reads
.type ib_rule_reads, @function
ib_rule_reads:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq 944(%r14), %rax
    movq %rax, 0(%rsp)
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    testq %r12, %r12
    je ib_rule_reads__no
    movl 36(%rbx), %eax
    leaq (%rbp,%rax,8), %r13
    movq %rcx, %rax
    shlq $4, %rax
    addq %rax, %r13
    movq %r12, %rdi
    movl 28(%rbx), %esi
    movl 24(%rbx), %edx
    subq %rsi, %rdx
    jae ib_rule_reads__nidx
    xorl %edx, %edx
ib_rule_reads__nidx:
    movl 4(%r13), %r8d
    callq ib_iota_parts_of
    testq %rax, %rax
    je ib_rule_reads__no
    movq %rax, 8(%rsp)
    movl 0(%r13), %edi
    callq env_find
    testq %rax, %rax
    je ib_rule_reads__no
    cmpb $5, 0(%rax)
    jne ib_rule_reads__no
    movq %rax, 16(%rsp)
    movq %rax, %rdi
    movq %rdx, %rsi
    movq %rbx, %rdx
    movq %r13, %rcx
    movq %rbp, %r8
    callq ib_iota_parts_at
    testq %rax, %rax
    je ib_rule_reads__no
    movq %rbx, %rdi
    movq %r13, %rsi
    movq 8(%rsp), %rdx
    movq %rax, %rcx
    movq 16(%rsp), %rax
    movl 24(%rax), %r8d
    callq ib_iota_parts_rel
    jmp ib_rule_reads__ret
ib_rule_reads__no:
    xorl %eax, %eax
ib_rule_reads__ret:
    movq 0(%rsp), %rcx
    movq %rcx, 944(%r14)
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_rule_reads, .-ib_rule_reads
