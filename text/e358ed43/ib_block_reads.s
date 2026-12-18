# @function ib_block_reads

.text
.globl ib_block_reads
.type ib_block_reads, @function
ib_block_reads:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq 944(%r14), %rax
    movq %rax, 0(%rsp)
    movq %rdi, %rbx
    leaq (%rdi,%rsi), %rbp
ib_block_reads__loop:
    cmpq %rbp, %rbx
    jae ib_block_reads__yes
    movq 1400(%r14), %rax
    movq %rbx, %rcx
    shlq $4, %rcx
    movl 12(%rax,%rcx), %eax
    movq 1392(%r14), %rcx
    leaq (%rcx,%rax,8), %r12
    cmpb $6, 0(%r12)
    jne ib_block_reads__next
    movq %r12, %rdi
    callq ib_iota_rec_of
    movq %rax, 8(%rsp)
    xorl %r13d, %r13d
ib_block_reads__rules:
    movl 32(%r12), %eax
    cmpq %rax, %r13
    jae ib_block_reads__recdone
    movq %r12, %rdi
    movq 1392(%r14), %rsi
    movq 8(%rsp), %rdx
    movq %r13, %rcx
    callq ib_rule_reads
    testl %eax, %eax
    je ib_block_reads__ret
    addq $1, %r13
    jmp ib_block_reads__rules
ib_block_reads__recdone:
    movq 0(%rsp), %rax
    movq %rax, 944(%r14)
ib_block_reads__next:
    addq $1, %rbx
    jmp ib_block_reads__loop
ib_block_reads__yes:
    movl $1, %eax
ib_block_reads__ret:
    movq 0(%rsp), %rcx
    movq %rcx, 944(%r14)
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_block_reads, .-ib_block_reads
