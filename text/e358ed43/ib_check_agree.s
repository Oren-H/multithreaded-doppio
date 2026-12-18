# @function ib_check_agree

.text
.globl ib_check_agree
.type ib_check_agree, @function
ib_check_agree:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl 12(%rdi), %r13d
    movl 0(%rdi), %r12d
    movq 48(%rdi), %rbx
    movl 4(%rbx), %eax
    movq %rax, 0(%rsp)
    movl (%rsi), %eax
    movq %rax, 8(%rsp)
    leaq 4(%rsi), %rbp
    addq $40, %rbx
    decq %r12
    je ib_check_agree__done
ib_check_agree__loop:
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, 16(%rsp)
    movq %r13, %rdi
    movl 4(%rbx), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_reject
    movq %rdx, %rdi
    movq 16(%rsp), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq ib_check_struct_doms
    testl %eax, %eax
    je cl_reject
    movl (%rbp), %edi
    movq 8(%rsp), %rsi
    callq lvl_equiv
    cmpl $1, %eax
    je ib_check_agree__next
    testl %eax, %eax
    je cl_reject
    jmp cl_decline
ib_check_agree__next:
    addq $40, %rbx
    addq $4, %rbp
    decq %r12
    jne ib_check_agree__loop
ib_check_agree__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_agree, .-ib_check_agree
