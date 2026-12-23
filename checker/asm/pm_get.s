# @function pm_get
.text
.globl pm_get
.type pm_get, @function
pm_get:
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 600(%r14), %ecx
    shrq %cl, %rax
    andq $-32, %rax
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
    jne pm_get__miss
    cmpb %cl, 25(%rax)
    jne pm_get__miss
    movzbl 24(%rax), %eax
    addl $1, %eax
    retq
pm_get__miss:
    xorl %eax, %eax
    retq
.size pm_get, .-pm_get
