# @function leqv_put

.text
.globl leqv_put
.type leqv_put, @function
leqv_put:
    movq %rsi, %rax
    shlq $32, %rax
    orq %rdi, %rax
    movabsq $11400714819323198485, %rsi
    imulq %rax, %rsi
    movzbl 632(%r14), %ecx
    shrq %cl, %rsi
    andq 624(%r14), %rsi
    addq 912(%r14), %rsi
    andl $1, %edx
    addl $1, %edx
    movq %rax, (%rsi)
    movq %rdx, 8(%rsi)
    retq
.size leqv_put, .-leqv_put
