# @function lazy_delta

.text
.globl lazy_delta
.type lazy_delta, @function
lazy_delta:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
lazy_delta__iter:
    subq $1, 64(%r14)
    jb cl_exhausted
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $5, %eax
    jne lazy_delta__pa
    movl 4(%r15,%rbx,4), %eax
    cmpl 8476(%r14), %eax
    je lazy_delta__off
lazy_delta__pb:
    movzbl 0(%r15,%rbp,4), %eax
    cmpl $5, %eax
    jne lazy_delta__pb2
    movl 4(%r15,%rbp,4), %eax
    cmpl 8476(%r14), %eax
    jne lazy_delta__none
lazy_delta__off:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq_offset
    cmpl $2, %eax
    jne lazy_delta__out
lazy_delta__none:
    cmpb $0, 1240(%r14)
    jne lazy_delta__fold_a
    movl 0(%r15,%rbx,4), %eax
    orl 0(%r15,%rbp,4), %eax
    testl $256, %eax
    jne lazy_delta__step
lazy_delta__fold_a:
    movq %rbx, %rdi
    movq %r12, %rsi
    callq reduce_nat
    testq %rax, %rax
    je lazy_delta__fold_b
    movq %rax, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta__out
lazy_delta__fold_b:
    movq %rbp, %rdi
    movq %r12, %rsi
    callq reduce_nat
    testq %rax, %rax
    je lazy_delta__step
    movq %rbx, %rdi
    movq %rax, %rsi
    movq %r12, %rdx
    callq defeq
    jmp lazy_delta__out
lazy_delta__step:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq lazy_delta_step
    testl %eax, %eax
    jne lazy_delta__stop
    movl %edx, %ebx
    shrq $32, %rdx
    movq %rdx, %rbp
    jmp lazy_delta__iter
lazy_delta__stop:
    cmpl $1, %eax
    je lazy_delta__out
    cmpl $2, %eax
    je lazy_delta__false
    movq %rbp, %rdx
    shlq $32, %rdx
    orq %rbx, %rdx
    movl $2, %eax
    jmp lazy_delta__out
lazy_delta__false:
    xorl %eax, %eax
lazy_delta__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
lazy_delta__pa:
    cmpl $9, %eax
    je lazy_delta__off
    cmpl 8472(%r14), %ebx
    jne lazy_delta__pb
    jmp lazy_delta__off
lazy_delta__pb2:
    cmpl $9, %eax
    je lazy_delta__off
    cmpl 8472(%r14), %ebp
    jne lazy_delta__none
    jmp lazy_delta__off
.size lazy_delta, .-lazy_delta
