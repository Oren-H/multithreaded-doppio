# @function ib_check_ctors

.text
.globl ib_check_ctors
.type ib_check_ctors, @function
ib_check_ctors:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movl 24(%rbx), %ecx
    testl $1, %ecx
    setne %cl
    movzbl %cl, %ecx
    movl %esi, %esi
    leaq (%rsi,%rcx,2), %rax
    movq %rax, 0(%rsp)
    movq 48(%rbx), %rbp
    movl 0(%rbx), %r13d
ib_check_ctors__mem:
    testq %r13, %r13
    je ib_check_ctors__done
    movl 16(%rbp), %r12d
    imulq $24, %r12, %r12
    addq 56(%rbx), %r12
    movl 20(%rbp), %eax
    movq %rax, 8(%rsp)
ib_check_ctors__ctor:
    cmpq $0, 8(%rsp)
    je ib_check_ctors__next
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    movq 0(%rsp), %rcx
    callq ib_check_sum_ctor
    addq $24, %r12
    decq 8(%rsp)
    jmp ib_check_ctors__ctor
ib_check_ctors__next:
    addq $40, %rbp
    decq %r13
    jmp ib_check_ctors__mem
ib_check_ctors__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_ctors, .-ib_check_ctors
