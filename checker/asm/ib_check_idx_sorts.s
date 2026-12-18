# @function ib_check_idx_sorts

.text
.globl ib_check_idx_sorts
.type ib_check_idx_sorts, @function
ib_check_idx_sorts:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq 48(%rbx), %rbp
    movl 0(%rbx), %r12d
    movl 12(%rbx), %r13d
ib_check_idx_sorts__mem:
    testq %r12, %r12
    je ib_check_idx_sorts__done
    movl 12(%rbp), %edi
    addq %r13, %rdi
    movl 4(%rbp), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_exhausted
    leaq (%rdx,%r13,4), %rdi
    movl 12(%rbp), %esi
    movq %r13, %rdx
    movl 20(%rbx), %ecx
    movl $1, %r8d
    xorl %r9d, %r9d
    callq ib_field_sorts
    addq $40, %rbp
    decq %r12
    jmp ib_check_idx_sorts__mem
ib_check_idx_sorts__done:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_idx_sorts, .-ib_check_idx_sorts
