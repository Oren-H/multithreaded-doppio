# @function pi_residual

.text
.globl pi_residual
.type pi_residual, @function
pi_residual:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rsi, %rbx
    movq %rdx, %rbp
    xorl %r12d, %r12d
    xorl %r13d, %r13d
    movl %edi, %eax
pi_residual__loop:
    cmpq %rbp, %r12
    je pi_residual__end
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne pi_residual__notpi
    movl 8(%r15,%rax,4), %eax
    addq $1, %r12
    jmp pi_residual__loop
pi_residual__notpi:
    cmpl $1, %ecx
    jne pi_residual__none
    cmpq %r13, %r12
    je pi_residual__none
    movl %eax, %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_m
    movq %r12, %r13
    movl %eax, %eax
    jmp pi_residual__loop
pi_residual__end:
    movl %eax, %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_m
    movl %eax, %eax
    jmp pi_residual__out
pi_residual__none:
    xorl %eax, %eax
pi_residual__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size pi_residual, .-pi_residual
