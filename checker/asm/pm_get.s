# @function pm_get
.text
.globl pm_get
.type pm_get, @function
pm_get:
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    imulq $-1640531535, %rdx, %rax
    shrq $27, %rax
    andq 592(%r14), %rax
    addq 896(%r14), %rax
    movzbl 1240(%r14), %ecx
    cmpq %rdx, 0(%rax)
    jne pm_get__way1
    cmpb %cl, 9(%rax)
    jne pm_get__way1
    movzbl 8(%rax), %eax
    addl $1, %eax
    retq
pm_get__way1:
    cmpq %rdx, 16(%rax)
    jne pm_get__mark
    cmpb %cl, 25(%rax)
    jne pm_get__miss
    movzbl 24(%rax), %eax
    addl $1, %eax
    retq
pm_get__mark:
    cmpq $-1, 16(%rax)
    jne pm_get__miss
    movq %rdx, %r8
    subq $8, %rsp
    callq pm_far
    addq $8, %rsp
    movl %ecx, %eax
    retq
pm_get__miss:
    xorl %eax, %eax
    retq
.size pm_get, .-pm_get
