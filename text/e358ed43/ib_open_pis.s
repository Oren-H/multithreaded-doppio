# @function ib_open_pis

.text
.globl ib_open_pis
.type ib_open_pis, @function
ib_open_pis:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdx
    movq %rdi, %rbp
    movl %esi, %ebx
    movq 944(%r14), %r12
    xorl %r13d, %r13d
ib_open_pis__loop:
    testq %rbp, %rbp
    je ib_open_pis__done
    cmpb $7, 0(%r15,%rbx,4)
    jne ib_open_pis__none
    movl 4(%r15,%rbx,4), %edi
    leaq (%r12,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    movq (%rsp), %rdi
    addq %r13, %rdi
    movl %eax, %esi
    callq st_mk_fvar
    leaq (%r12,%r13,4), %rcx
    movq 952(%r14), %rdx
    subq %rcx, %rdx
    cmpq $4, %rdx
    jb cl_exhausted
    movl %eax, (%rcx)
    addq $1, %r13
    movl 8(%r15,%rbx,4), %ebx
    subq $1, %rbp
    jmp ib_open_pis__loop
ib_open_pis__done:
    movl %ebx, %edi
    leaq (%r12,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    leaq (%r12,%r13,4), %rcx
    movq %rcx, %rdx
    andq $4, %rdx
    addq %rdx, %rcx
    movq %rcx, 944(%r14)
    jmp ib_open_pis__ret
ib_open_pis__none:
    xorl %eax, %eax
ib_open_pis__ret:
    movq %r12, %rdx
    popq %rcx
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_open_pis, .-ib_open_pis
