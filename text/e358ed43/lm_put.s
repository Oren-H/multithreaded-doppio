# @function lm_put

.text
.globl lm_put
.type lm_put, @function
lm_put:
    movl %edi, %r8d
    movl %r9d, %eax
    shlq $32, %rax
    orq %rax, %r8
    movl 528(%r14), %eax
    shlq $35, %rax
    orq %rax, %r8
    movabsq $11400714819323198485, %rax
    imulq %r8, %rax
    movzbl 664(%r14), %ecx
    shrq %cl, %rax
    andq $-32, %rax
    addq 1480(%r14), %rax
    movq 0(%rax), %rcx
    movq 8(%rax), %r10
    movq %rcx, 16(%rax)
    movq %r10, 24(%rax)
    movq %r8, 0(%rax)
    movq %rdx, 8(%rax)
    retq
.size lm_put, .-lm_put
