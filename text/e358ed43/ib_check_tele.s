# @function ib_check_tele

.text
.globl ib_check_tele
.type ib_check_tele, @function
ib_check_tele:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 0(%rbp), %edi
    movq 24(%rbp), %rsi
    movl 4(%rbp), %edx
    xorl %ecx, %ecx
    callq check_constant_val
    movl 12(%rbx), %edi
    movl 12(%rbp), %eax
    addq %rax, %rdi
    movl 4(%rbp), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je cl_reject
    cmpb $3, (%r15,%rax,4)
    jne cl_reject
    movl 8(%r15,%rax,4), %eax
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_check_tele, .-ib_check_tele
