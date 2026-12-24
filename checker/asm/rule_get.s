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
    jne rule_get__spare
    cmpl %esi, 8(%rdx)
    jne rule_get__spare
    movl 12(%rdx), %eax
    retq
rule_get__spare:
    jmp rule_get_spare
    xorl %eax, %eax
.size rule_get, .-rule_get
