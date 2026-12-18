# @function ib_class_fe_r

.text
.globl ib_class_fe_r
.type ib_class_fe_r, @function
ib_class_fe_r:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq 64(%rdi), %rbx
    movl 8(%rdi), %ebp
    movq %rsi, %r12
    leaq 0(,%rbp,4), %rdi
    callq ib_alloc
    movq %rax, 0(%rsp)
    movq %rax, %r13
ib_class_fe_r__loop:
    testq %rbp, %rbp
    je ib_class_fe_r__done
    movl $64, %edi
    callq ib_alloc
    movl 0(%r12), %ecx
    movl 4(%r12), %edx
    movq 8(%r12), %rsi
    movl 8(%rbx), %edi
    movl 12(%rbx), %r8d
    shlq $32, %r8
    orq %r8, %rdi
    movq $6, 0(%rax)
    movl %ecx, 8(%rax)
    movl %edx, 12(%rax)
    movq %rsi, 16(%rax)
    movq %rdi, 24(%rax)
    movq $0, 32(%rax)
    movq $0, 40(%rax)
    movq $0, 48(%rax)
    movq $0, 56(%rax)
    movl %ecx, 0(%r13)
    xorl %edi, %edi
    movq %rax, %rsi
    callq ib_crec_make
    movq %rax, %rdi
    callq ovl_push
    addq $48, %rbx
    addq $16, %r12
    addq $4, %r13
    subq $1, %rbp
    jmp ib_class_fe_r__loop
ib_class_fe_r__done:
    movq 0(%rsp), %rax
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_fe_r, .-ib_class_fe_r
