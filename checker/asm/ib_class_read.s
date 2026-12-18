# @function ib_class_read

.text
.globl ib_class_read
.type ib_class_read, @function
ib_class_read:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $72, %rsp
    movq 944(%r14), %rax
    movq %rax, 0(%rsp)
    movq %rdi, 8(%rsp)
    movq %rsi, 16(%rsp)
    movl 8(%rdi), %eax
    testq %rax, %rax
    je ib_class_read__none
    movq 64(%rdi), %rbx
    movl 12(%rdi), %edi
    movl 4(%rbx), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je ib_class_read__none
    movq 8(%rsp), %rdi
    movl 12(%rbx), %esi
    movl 12(%rdi), %ecx
    subq %rcx, %rsi
    jae ib_class_read__n
    xorl %esi, %esi
ib_class_read__n:
    movq %rsi, 56(%rsp)
    movl %eax, %edx
    callq ib_class_read_slots
    testq %rax, %rax
    je ib_class_read__none
    movq %rax, 48(%rsp)
    movq %rdx, 24(%rsp)
    movq %rcx, 32(%rsp)
    movq 8(%rsp), %rax
    movl 8(%rax), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 40(%rsp)
    movq %rax, %r13
    movq 8(%rsp), %rax
    movl 8(%rax), %ebp
    movq 64(%rax), %rbx
    movl 12(%rax), %r12d
ib_class_read__loop:
    testq %rbp, %rbp
    je ib_class_read__done
    movl 8(%rbx), %edi
    addq $1, %rdi
    movl 4(%rbx), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je ib_class_read__none
    movl %eax, %ecx
ib_class_read__hd:
    movzbl 0(%r15,%rcx,4), %edx
    cmpl $5, %edx
    jne ib_class_read__hd_done
    movl 4(%r15,%rcx,4), %ecx
    jmp ib_class_read__hd
ib_class_read__hd_done:
    cmpl $2, %edx
    jne ib_class_read__none
    movl 8(%r15,%rcx,4), %ecx
    movq %r12, %rdi
    movq 24(%rsp), %rsi
    movq 32(%rsp), %rdx
    callq ib_class_of_motive_var
    testq %rax, %rax
    js ib_class_read__none
    movl %eax, 0(%r13)
    addq $4, %r13
    addq $48, %rbx
    subq $1, %rbp
    jmp ib_class_read__loop
ib_class_read__done:
    movq 16(%rsp), %rax
    movq 56(%rsp), %rcx
    movq 32(%rsp), %rdx
    movq 48(%rsp), %rsi
    movq 40(%rsp), %rdi
    movl %ecx, 0(%rax)
    movl %edx, 4(%rax)
    movq %rsi, 8(%rax)
    movq %rdi, 16(%rax)
    movl $1, %eax
    jmp ib_class_read__ret
ib_class_read__none:
    movq 0(%rsp), %rax
    movq %rax, 944(%r14)
    xorl %eax, %eax
ib_class_read__ret:
    addq $72, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_read, .-ib_class_read
