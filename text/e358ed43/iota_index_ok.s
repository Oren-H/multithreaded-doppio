# @function iota_index_ok

.text
.globl iota_index_ok
.type iota_index_ok, @function
iota_index_ok:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %r9, 0(%rsp)
    movq %rdx, %r12
    shrq $32, %r12
    movq %rcx, %rbx
    movq %r8, %r13
    movl %edx, %edx
    callq pi_residual
    testq %rax, %rax
    je iota_index_ok__false
    movq %rax, 8(%rsp)
    movl %eax, %edi
    callq spine_len
    movq %rax, %r8
    leaq 15(,%rax,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
iota_index_ok__room:
    cmpq %rcx, %rax
    jb cl_exhausted
    movq 8(%rsp), %rdi
    movq 0(%rsp), %r9
    movq %rsp, %rbp
    subq %rcx, %rsp
    movq %r9, %r10
    movq %r8, %r9
    movq %rsp, %rsi
    movq %r8, %rdx
    movq %r10, 0(%rbp)
    movq %r9, 16(%rbp)
    callq spine_fill
    movq 16(%rbp), %rax
    cmpq %r12, %rax
    jbe iota_index_ok__empty
    subq %r12, %rax
    movq %rax, 16(%rbp)
    leaq (%rsp,%r12,4), %rdi
    movq %rbx, %rsi
    movq %rax, %rdx
    cmpq %r13, %rdx
    jbe iota_index_ok__min
    movq %r13, %rdx
iota_index_ok__min:
    movq 0(%rbp), %rcx
    callq defeq_list
    movq %rbp, %rsp
    testl %eax, %eax
    je iota_index_ok__false
    cmpq %r13, 16(%rsp)
    jne iota_index_ok__false
    jmp iota_index_ok__true
iota_index_ok__empty:
    movq %rbp, %rsp
    testq %r13, %r13
    jne iota_index_ok__false
iota_index_ok__true:
    movl $1, %eax
    jmp iota_index_ok__out
iota_index_ok__false:
    xorl %eax, %eax
iota_index_ok__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size iota_index_ok, .-iota_index_ok
