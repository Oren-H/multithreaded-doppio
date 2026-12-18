# @function ib_check_inds

.text
.globl ib_check_inds
.type ib_check_inds, @function
ib_check_inds:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movl %esi, %eax
    movq %rax, 0(%rsp)
    movl 0(%rbx), %ebp
    testq %rbp, %rbp
    je cl_exhausted
    leaq 15(,%rbp,4), %rbp
    andq $-16, %rbp
ib_check_inds__room:
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rbp, %rax
    jb cl_exhausted
    subq %rbp, %rsp
    xorl %r12d, %r12d
    movq 48(%rbx), %r13
ib_check_inds__tele:
    movq %rbx, %rdi
    movq %r13, %rsi
    callq ib_check_tele
    movl %eax, (%rsp,%r12,4)
    incq %r12
    addq $40, %r13
    movl 0(%rbx), %eax
    cmpq %rax, %r12
    jne ib_check_inds__tele
    movq %rbx, %rdi
    movq %rsp, %rsi
    callq ib_check_agree
    movq %rbx, %rdi
    movl (%rsp), %esi
    callq ib_with_sort
    movq %rax, %rbx
    addq %rbp, %rsp
    xorl %r12d, %r12d
    movq 48(%rbx), %r13
ib_check_inds__push:
    movl $64, %edi
    callq ib_alloc
    movq %rax, %rbp
    movq %rbx, %rdi
    movq %r12, %rsi
    movq 0(%rsp), %rdx
    movq %rbp, %rcx
    callq ib_caps_at
    movl 0(%r13), %eax
    movl %eax, 8(%rbp)
    movl 8(%r13), %eax
    movl %eax, 12(%rbp)
    movq 24(%r13), %rax
    movq %rax, 16(%rbp)
    xorl %edi, %edi
    movq %rbp, %rsi
    callq ib_crec_make
    movq %rax, %rdi
    callq ovl_push
    incq %r12
    addq $40, %r13
    movl 0(%rbx), %eax
    cmpq %rax, %r12
    jne ib_check_inds__push
    movq %rbx, %rax
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_inds, .-ib_check_inds
