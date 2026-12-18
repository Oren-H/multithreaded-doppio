# @function ib_inst_pis_with

.text
.globl ib_inst_pis_with
.type ib_inst_pis_with, @function
ib_inst_pis_with:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    xorl %r12d, %r12d
    movl %edx, %r13d
ib_inst_pis_with__loop:
    cmpq %rbp, %r12
    jae ib_inst_pis_with__done
    cmpb $7, 0(%r15,%r13,4)
    jne ib_inst_pis_with__none
    movl 8(%r15,%r13,4), %edi
    movl (%rbx,%r12,4), %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %r13d
    addq $1, %r12
    jmp ib_inst_pis_with__loop
ib_inst_pis_with__none:
    xorl %r13d, %r13d
ib_inst_pis_with__done:
    movl %r13d, %eax
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_inst_pis_with, .-ib_inst_pis_with
