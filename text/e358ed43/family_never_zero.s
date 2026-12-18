# @function family_never_zero former_never_zero

.text
.globl family_never_zero
.type family_never_zero, @function
family_never_zero:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testl $131072, 0(%rdi)
    jne family_never_zero__yes
    subq $8, %rsp
    movl %edx, %edx
    movq 8(%r15,%rdx,4), %rcx
    leaq 16(%r15,%rdx,4), %rdx
    callq former_never_zero
    addq $8, %rsp
    retq
family_never_zero__yes:
    movl $1, %eax
    retq
.size family_never_zero, .-family_never_zero
.globl former_never_zero
.type former_never_zero, @function
former_never_zero:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
    movl 16(%rbx), %eax
former_never_zero__res:
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne former_never_zero__resend
    movl 8(%r15,%rax,4), %eax
    jmp former_never_zero__res
former_never_zero__resend:
    movl 12(%rbx), %edi
    leaq (%rbp,%rdi,8), %rdi
    movl (%rdi), %r8d
    addq $4, %rdi
    movq %r12, %rsi
    movq %r13, %rdx
    cmpq %r8, %rdx
    jbe former_never_zero__nok
    movq %r8, %rdx
former_never_zero__nok:
    cmpl $3, %ecx
    jne former_never_zero__walk
    movl 8(%r15,%rax,4), %ecx
    callq lvl_subst
    movl %eax, %edi
    callq lvl_zeroness
    jmp former_never_zero__answer
former_never_zero__walk:
    movl 16(%rbx), %ecx
    callq inst_lparams
    movl %eax, %edi
    movl 24(%rbx), %esi
    movl 28(%rbx), %eax
    addq %rax, %rsi
    xorl %edx, %edx
    callq former_sort_loop
    testl %eax, %eax
    je former_never_zero__no
    movl %eax, %edi
    callq lvl_zeroness
former_never_zero__answer:
    testl %eax, %eax
    jne former_never_zero__no
    movl $1, %eax
    jmp former_never_zero__out
former_never_zero__no:
    xorl %eax, %eax
former_never_zero__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size former_never_zero, .-former_never_zero
