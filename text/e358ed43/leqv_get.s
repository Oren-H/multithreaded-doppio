# @function leqv_get

.text
.globl leqv_get
.type leqv_get, @function
leqv_get:
    movq %rsi, %rax
    shlq $32, %rax
    orq %rdi, %rax
    movabsq $11400714819323198485, %rdx
    imulq %rax, %rdx
    movzbl 632(%r14), %ecx
    shrq %cl, %rdx
    andq 624(%r14), %rdx
    addq 912(%r14), %rdx
    cmpq (%rdx), %rax
    jne leqv_get__miss
    movl 8(%rdx), %eax
    retq
leqv_get__miss:
    xorl %eax, %eax
    retq
.size leqv_get, .-leqv_get
