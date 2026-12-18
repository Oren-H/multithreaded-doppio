# @function ib_target_pi_doms_with

.text
.globl ib_target_pi_doms_with
.type ib_target_pi_doms_with, @function
ib_target_pi_doms_with:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %r12d
    movq 944(%r14), %rax
    movq %rax, 0(%rsp)
    leaq 0(,%rsi,4), %rdi
    callq ib_alloc
    movq %rax, 8(%rsp)
    movq %rax, %r13
ib_target_pi_doms_with__loop:
    testq %rbp, %rbp
    je ib_target_pi_doms_with__some
    movzbl 0(%r15,%r12,4), %eax
    cmpl $7, %eax
    jne ib_target_pi_doms_with__none
    movl 4(%r15,%r12,4), %eax
    movl 8(%r15,%r12,4), %edi
    movl 0(%rbx), %esi
    movl %eax, 0(%r13)
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %r12d
    addq $4, %rbx
    addq $4, %r13
    subq $1, %rbp
    jmp ib_target_pi_doms_with__loop
ib_target_pi_doms_with__some:
    movl $1, %eax
    movq 8(%rsp), %rdx
    jmp ib_target_pi_doms_with__ret
ib_target_pi_doms_with__none:
    movq 0(%rsp), %rax
    movq %rax, 944(%r14)
    xorl %eax, %eax
    xorl %edx, %edx
ib_target_pi_doms_with__ret:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_target_pi_doms_with, .-ib_target_pi_doms_with
