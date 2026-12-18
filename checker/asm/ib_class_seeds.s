# @function ib_class_seeds

.text
.globl ib_class_seeds
.type ib_class_seeds, @function
ib_class_seeds:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $72, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    leaq 32(%rsp), %rax
    movq $1, 0(%rax)
    movq 32(%rdi), %r9
    movq %r9, 8(%rax)
    movl 4(%rdi), %r9d
    movq %r9, 16(%rax)
    movq %rsi, 24(%rax)
    movq %rdx, 32(%rax)
    movq %rcx, %rbx
    movq %r8, %rbp
    imulq $24, %r8, %rdi
    addq $8, %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq $0, 0(%rax)
    leaq 8(%rax), %r12
ib_class_seeds__major:
    testq %rbp, %rbp
    je ib_class_seeds__ret
    movl 16(%rbx), %eax
    cmpl $4294967295, %eax
    jne ib_class_seeds__next
    movl 0(%rbx), %eax
    movl 4(%rbx), %ecx
    movl 8(%rbx), %edx
    movl %eax, 0(%r12)
    movl %ecx, 4(%r12)
    movl %edx, 16(%r12)
    movl %edx, 20(%r12)
    movl %edx, %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 8(%r12)
    xorl %r13d, %r13d
ib_class_seeds__ds:
    movl 16(%r12), %ecx
    cmpq %rcx, %r13
    jae ib_class_seeds__seeded
    movq 0(%rsp), %rax
    movq 24(%rbx), %rcx
    movl 0(%rcx,%r13,4), %r8d
    movq 8(%rax), %rdi
    movl 0(%rax), %esi
    movl 60(%rax), %edx
    movl 4(%rax), %ecx
    callq ib_replace_apps
    leaq 32(%rsp), %rdi
    movl %eax, %esi
    callq ib_replace_fvars
    movq 8(%r12), %rcx
    movl %eax, 0(%rcx,%r13,4)
    addq $1, %r13
    jmp ib_class_seeds__ds
ib_class_seeds__seeded:
    movq 24(%rsp), %rax
    addq $1, 0(%rax)
    addq $24, %r12
ib_class_seeds__next:
    addq $64, %rbx
    subq $1, %rbp
    jmp ib_class_seeds__major
ib_class_seeds__ret:
    movq 24(%rsp), %rax
    addq $72, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_seeds, .-ib_class_seeds
