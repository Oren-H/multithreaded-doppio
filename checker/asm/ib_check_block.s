# @function ib_check_block

.text
.globl ib_check_block
.type ib_check_block, @function
ib_check_block:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq 536(%r14), %rax
    movq %rax, 0(%rsp)
    xorl %eax, %eax
    movq 48(%rbx), %rdx
    movl 0(%rbx), %ecx
ib_check_block__sum:
    testq %rcx, %rcx
    je ib_check_block__sumdone
    movl 20(%rdx), %r8d
    addq %r8, %rax
    addq $40, %rdx
    decq %rcx
    jmp ib_check_block__sum
ib_check_block__sumdone:
    movq %rax, %r13
    leaq 0(,%rax,4), %rdi
    callq ib_alloc
    movq %rax, %r12
    movq %rax, %r10
    movq 48(%rbx), %rdx
    movl 0(%rbx), %ecx
ib_check_block__fill:
    testq %rcx, %rcx
    je ib_check_block__filldone
    movl 16(%rdx), %r8d
    imulq $24, %r8, %r8
    addq 56(%rbx), %r8
    movl 20(%rdx), %r9d
ib_check_block__fctor:
    testq %r9, %r9
    je ib_check_block__fnext
    movl 0(%r8), %eax
    movl %eax, (%r10)
    addq $4, %r10
    addq $24, %r8
    decq %r9
    jmp ib_check_block__fctor
ib_check_block__fnext:
    addq $40, %rdx
    decq %rcx
    jmp ib_check_block__fill
ib_check_block__filldone:
    movq %r12, %rdi
    movq %r13, %rsi
    callq ib_name_nodup
    testl %eax, %eax
    je cl_reject
    movl 0(%rbx), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, %r12
    movq %rax, %r10
    movq 48(%rbx), %rdx
    movl 0(%rbx), %ecx
ib_check_block__mfill:
    testq %rcx, %rcx
    je ib_check_block__mdone
    movl 0(%rdx), %eax
    movl %eax, (%r10)
    addq $4, %r10
    addq $40, %rdx
    decq %rcx
    jmp ib_check_block__mfill
ib_check_block__mdone:
    movq %r12, %rdi
    movl 0(%rbx), %esi
    callq ib_name_nodup
    testl %eax, %eax
    je cl_reject
    movq 48(%rbx), %rdx
    movl 0(%rbx), %ecx
ib_check_block__bool:
    testq %rcx, %rcx
    je ib_check_block__booldone
    movl 0(%rdx), %eax
    cmpl 8364(%r14), %eax
    je cl_reject
    cmpl 8368(%r14), %eax
    je cl_reject
    addq $40, %rdx
    decq %rcx
    jmp ib_check_block__bool
ib_check_block__booldone:
    movq %rbx, %rdi
    callq ib_reduce_members
    movq %rax, %rbp
    movq %rbx, %rdi
    callq ib_is_rec
    movq %rbp, %rdi
    movl %eax, %esi
    callq ib_check_block_pass
    movq %rax, 16(%rsp)
    movq %rbx, %rdi
    callq ib_block_tables
    testq %rax, %rax
    je cl_exhausted
    movq %rax, 8(%rsp)
    movq 16(%rsp), %rdi
    movq %rax, %rsi
    callq ib_check_block_tail
    movq 0(%rsp), %rdi
    callq ovl_pop_to
    movq 8(%rsp), %rax
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_block, .-ib_check_block
