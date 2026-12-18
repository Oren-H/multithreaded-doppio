# @function rule_put

.text
.globl rule_put
.type rule_put, @function
rule_put:
    cmpl $0, 16(%r15,%rdi,4)
    je rule_put__skip
    shlq $32, %rdx
    orq %rdi, %rdx
    movq %rcx, %r8
    shlq $32, %r8
    orq %rsi, %r8
    movabsq $11400714819323198485, %r9
    movq %rdx, %rax
    imulq %r9, %rax
    xorq %rsi, %rax
    imulq %r9, %rax
    movzbl 616(%r14), %ecx
    shrq %cl, %rax
    andq 608(%r14), %rax
    addq 904(%r14), %rax
    movq %rdx, (%rax)
    movq %r8, 8(%rax)
rule_put__skip:
    retq
.size rule_put, .-rule_put
