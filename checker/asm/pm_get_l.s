# @function pm_get_l
.text
.globl pm_get_l
.type pm_get_l, @function
pm_get_l:
    cmpq $0, 536(%r14)
    je pm_get_l__miss
    movq %rsi, %r8
    shlq $32, %r8
    orq %rdi, %r8
    imulq $-1640531535, %r8, %rax
    shrq $27, %rax
    andq 592(%r14), %rax
    addq 896(%r14), %rax
    movzbl 1240(%r14), %ecx
    movl 3860(%r14), %r9d
    shlq $24, %r9
    leaq 2(%r9,%rcx), %r9
    shlq $8, %r9
    cmpq %r8, 0(%rax)
    jne pm_get_l__way1
    movq 8(%rax), %r10
    subq %r9, %r10
    cmpq $1, %r10
    ja pm_get_l__way1
    leal 1(%r10), %eax
    retq
pm_get_l__way1:
    cmpq %r8, 16(%rax)
    jne pm_get_l__mark
    movq 24(%rax), %r10
    subq %r9, %r10
    cmpq $1, %r10
    ja pm_get_l__miss
    leal 1(%r10), %eax
    retq
pm_get_l__mark:
    cmpq $-1, 16(%rax)
    jne pm_get_l__miss
    addl $2, %ecx
    subq $8, %rsp
    callq pm_far
    addq $8, %rsp
    movl %ecx, %eax
    retq
pm_get_l__miss:
    xorl %eax, %eax
    retq
.size pm_get_l, .-pm_get_l
