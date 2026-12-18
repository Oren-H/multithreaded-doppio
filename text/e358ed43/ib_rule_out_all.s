# @function ib_rule_out_all

.text
.globl ib_rule_out_all
.type ib_rule_out_all, @function
ib_rule_out_all:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq 0(%rdi), %rbp
    movq %rbp, %rdi
    shlq $5, %rdi
    movq %rbp, %rax
    shlq $6, %rax
    addq %rax, %rdi
    addq $8, %rdi
    callq ib_alloc
    movq %rbp, 0(%rax)
    leaq 8(%rbx), %rcx
    leaq 8(%rax), %rdx
    movq %rbp, %r8
    shlq $5, %r8
    addq %rdx, %r8
ib_rule_out_all__loop:
    testq %rbp, %rbp
    je ib_rule_out_all__ret
    movq 0(%rcx), %rsi
    movq 8(%rcx), %rdi
    movq 16(%rcx), %r9
    movq %rsi, 0(%rdx)
    movq %rdi, 8(%rdx)
    movq %r8, 16(%rdx)
    movq $0, 24(%rdx)
    movq 0(%r9), %rsi
    movq %rsi, 0(%r8)
    movq 8(%r9), %rsi
    movq %rsi, 8(%r8)
    movq 16(%r9), %rsi
    movq %rsi, 16(%r8)
    movq 24(%r9), %rsi
    movq %rsi, 24(%r8)
    movq 32(%r9), %rsi
    movq %rsi, 32(%r8)
    movq 40(%r9), %rsi
    movq %rsi, 40(%r8)
    movq 48(%r9), %rsi
    movq %rsi, 48(%r8)
    movl 60(%r9), %esi
    shlq $32, %rsi
    movq %rsi, 56(%r8)
    addq $32, %rcx
    addq $32, %rdx
    addq $64, %r8
    subq $1, %rbp
    jmp ib_rule_out_all__loop
ib_rule_out_all__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_rule_out_all, .-ib_rule_out_all
