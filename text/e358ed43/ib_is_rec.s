# @function ib_is_rec

.text
.globl ib_is_rec
.type ib_is_rec, @function
ib_is_rec:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    movq %rsp, %rbp
    movl 0(%rdi), %edx
    movq %rdx, %rcx
    shlq $2, %rcx
    addq $15, %rcx
    shrq $4, %rcx
    shlq $4, %rcx
    addq $40, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rdx, 0(%rsp)
    movq %rdx, 8(%rsp)
    movq 56(%rdi), %rax
    movq %rax, 24(%rsp)
    movq 48(%rdi), %r12
    movq %r12, %rsi
    xorl %eax, %eax
    testq %rdx, %rdx
    je ib_is_rec__mem
ib_is_rec__fill:
    movl 0(%rsi), %r8d
    movl %r8d, 32(%rsp,%rax,4)
    addq $40, %rsi
    incq %rax
    cmpq %rdx, %rax
    jne ib_is_rec__fill
ib_is_rec__mem:
    cmpq $0, 8(%rsp)
    je ib_is_rec__no
    movl 16(%r12), %ebx
    imulq $24, %rbx, %rbx
    addq 24(%rsp), %rbx
    movl 20(%r12), %eax
    movq %rax, 16(%rsp)
ib_is_rec__ctor:
    cmpq $0, 16(%rsp)
    je ib_is_rec__mnext
    movl 4(%rbx), %r13d
ib_is_rec__pi:
    movl 0(%r15,%r13,4), %eax
    cmpb $7, %al
    jne ib_is_rec__cnext
    leaq 32(%rsp), %rdi
    movq 0(%rsp), %rsi
    movl 4(%r15,%r13,4), %edx
    movl 8(%r15,%r13,4), %r13d
    callq ib_mentions_any
    testl %eax, %eax
    jne ib_is_rec__yes
    jmp ib_is_rec__pi
ib_is_rec__cnext:
    addq $24, %rbx
    movq 16(%rsp), %rax
    decq %rax
    movq %rax, 16(%rsp)
    jmp ib_is_rec__ctor
ib_is_rec__mnext:
    addq $40, %r12
    movq 8(%rsp), %rax
    decq %rax
    movq %rax, 8(%rsp)
    jmp ib_is_rec__mem
ib_is_rec__yes:
    movl $1, %eax
    jmp ib_is_rec__out
ib_is_rec__no:
    xorl %eax, %eax
ib_is_rec__out:
    movq %rbp, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_is_rec, .-ib_is_rec
