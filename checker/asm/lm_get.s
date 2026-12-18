# @function lm_get

.text
.globl lm_get
.type lm_get, @function
lm_get:
    movl %edi, %edx
    movl %r9d, %eax
    shlq $32, %rax
    orq %rax, %rdx
    movl 528(%r14), %eax
    shlq $35, %rax
    orq %rax, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 664(%r14), %ecx
    shrq %cl, %rax
    andq $-32, %rax
    addq 1480(%r14), %rax
    cmpq %rdx, 0(%rax)
    jne lm_get__way1
    movl 8(%rax), %eax
    retq
lm_get__way1:
    cmpq %rdx, 16(%rax)
    jne lm_get__miss
    movl 24(%rax), %eax
    retq
lm_get__miss:
    xorl %eax, %eax
    retq
.size lm_get, .-lm_get
