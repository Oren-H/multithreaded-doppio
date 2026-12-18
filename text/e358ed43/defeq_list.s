# @function defeq_list

.text
.globl defeq_list
.type defeq_list, @function
defeq_list:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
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
    testq %r12, %r12
    je defeq_list__true
    movl (%rbx), %edi
    movl (%rbp), %esi
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je defeq_list__false
    addq $4, %rbx
    addq $4, %rbp
    subq $1, %r12
    jmp defeq_list__loop
defeq_list__true:
    movl $1, %eax
    jmp defeq_list__out
defeq_list__false:
    xorl %eax, %eax
defeq_list__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size defeq_list, .-defeq_list
