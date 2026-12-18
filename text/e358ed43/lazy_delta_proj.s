# @function lazy_delta_proj

.text
.globl lazy_delta_proj
.type lazy_delta_proj, @function
lazy_delta_proj:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %r13
    movq %rsi, 0(%rsp)
    movq %rdx, %rbx
    movq %rcx, %rbp
    movq %r8, %r12
lazy_delta_proj__iter:
    subq $1, 64(%r14)
    jb cl_exhausted
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq lazy_delta_step
    testl %eax, %eax
    jne lazy_delta_proj__stop
    movl %edx, %ebx
    shrq $32, %rdx
    movq %rdx, %rbp
    jmp lazy_delta_proj__iter
lazy_delta_proj__stop:
    cmpl $1, %eax
    je lazy_delta_proj__out
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    movq %rbx, %rdx
    movq %r12, %rcx
    callq reduce_proj
    testq %rax, %rax
    je lazy_delta_proj__plain
    movq %rax, 8(%rsp)
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    movq %rbp, %rdx
    movq %r12, %rcx
    callq reduce_proj
    testq %rax, %rax
    je lazy_delta_proj__plain
    movq 8(%rsp), %rdi
    movq %rax, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta_proj__out
lazy_delta_proj__plain:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq
lazy_delta_proj__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size lazy_delta_proj, .-lazy_delta_proj
