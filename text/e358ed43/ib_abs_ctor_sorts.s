# @function ib_abs_ctor_sorts

.text
.globl ib_abs_ctor_sorts
.type ib_abs_ctor_sorts, @function
ib_abs_ctor_sorts:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movl %esi, %esi
    movq %rsi, 0(%rsp)
    movq 944(%r14), %rax
    movq %rax, 8(%rsp)
    movq %rdx, %rbp
    movq %r8, %r12
    movq %rcx, %r13
ib_abs_ctor_sorts__loop:
    testq %r13, %r13
    je ib_abs_ctor_sorts__done
    movq 16(%rbx), %rdi
    movl 0(%r12), %esi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_exhausted
    movl 8(%rbp), %edi
    movl 0(%r12), %esi
    movl 4(%rbx), %edx
    movl 0(%rbx), %eax
    addq %rax, %rdx
    callq ib_open_pis
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, %rdi
    movl 8(%rbp), %esi
    movl 4(%rbx), %edx
    movl 0(%rbx), %eax
    addq %rax, %rdx
    movl 56(%rbx), %ecx
    movq 0(%rsp), %r8
    xorl %r9d, %r9d
    callq ib_field_sorts
    movq 8(%rsp), %rax
    movq %rax, 944(%r14)
    addq $24, %rbp
    addq $16, %r12
    decq %r13
    jmp ib_abs_ctor_sorts__loop
ib_abs_ctor_sorts__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_abs_ctor_sorts, .-ib_abs_ctor_sorts
