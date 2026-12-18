# @function rule_get

.text
.globl rule_get
.type rule_get, @function
rule_get:
    movq %rdx, %rax
    shlq $32, %rax
    orq %rdi, %rax
    movabsq $11400714819323198485, %rcx
    movq %rax, %rdx
    imulq %rcx, %rdx
    xorq %rsi, %rdx
    imulq %rcx, %rdx
    movzbl 616(%r14), %ecx
    shrq %cl, %rdx
    andq 608(%r14), %rdx
    addq 904(%r14), %rdx
    cmpq (%rdx), %rax
    jne rule_get__miss
    movq 8(%rdx), %rax
    cmpl %esi, %eax
    jne rule_get__miss
    shrq $32, %rax
    retq
rule_get__miss:
    xorl %eax, %eax
    retq
.size rule_get, .-rule_get
