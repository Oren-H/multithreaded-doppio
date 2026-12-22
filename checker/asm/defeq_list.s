# @function defeq_list
.text
.globl defeq_list
.type defeq_list, @function
defeq_list:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testq %rdx, %rdx
    je defeq_list__empty
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
defeq_list__loop:
    movl (%rbx), %edi
    movl (%rbp), %esi
    cmpl %esi, %edi
    jne defeq_list__call
    subq $1, 64(%r14)
    jb cl_exhausted
defeq_list__next:
    addq $4, %rbx
    addq $4, %rbp
    subq $1, %r12
    jne defeq_list__loop
    movl $1, %eax
defeq_list__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_list__call:
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    jne defeq_list__next
    xorl %eax, %eax
    jmp defeq_list__out
defeq_list__empty:
    movl $1, %eax
    retq
.size defeq_list, .-defeq_list
