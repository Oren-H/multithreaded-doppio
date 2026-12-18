# @function ib_rec_fire

.text
.globl ib_rec_fire
.type ib_rec_fire, @function
ib_rec_fire:
    movl 16(%rsi), %eax
    cmpl 0(%rdi), %eax
    jb ib_rec_fire__plain0
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rsi, %rbx
    movl 8(%rbx), %edi
    movl 4(%rbx), %esi
    callq ib_strip_pis_body
    testq %rax, %rax
    je ib_rec_fire__plain
    cmpb $7, 0(%r15,%rax,4)
    jne ib_rec_fire__plain
    movl 4(%r15,%rax,4), %ebp
    movl %ebp, %edi
    callq spine_len
    cmpb $4, 0(%r15,%rdx,4)
    jne ib_rec_fire__plain
    movl 12(%r15,%rdx,4), %r12d
    movq %rax, %r13
    movl 8(%rbx), %eax
    movl 12(%rbx), %ecx
    xorl %edx, %edx
    subq %rcx, %rax
    cmovbq %rdx, %rax
    movq %rax, 0(%rsp)
    movq %r13, %rcx
    subq %rax, %rcx
    cmovbq %rdx, %rcx
    movq %rcx, 8(%rsp)
    movq 8(%r15,%r12,4), %rax
    leaq 1(%rax), %rdx
    andq $-2, %rdx
    leaq 2(%rcx), %rdi
    andq $-2, %rdi
    addq %rdx, %rdi
    leaq 8(,%rdi,4), %rdi
    callq ib_alloc
    movq %rax, 16(%rsp)
    movq 8(%r15,%r12,4), %rcx
    movq %rcx, %rsi
    shlq $32, %rsi
    orq $1, %rsi
    movq %rsi, 0(%rax)
    leaq 16(%r15,%r12,4), %rdx
    leaq 8(%rax), %r8
ib_rec_fire__lev:
    testq %rcx, %rcx
    je ib_rec_fire__levend
    movl 0(%rdx), %eax
    movl %eax, 0(%r8)
    addq $4, %rdx
    addq $4, %r8
    subq $1, %rcx
    jmp ib_rec_fire__lev
ib_rec_fire__levend:
    testq $4, %r8
    je ib_rec_fire__levpad
    movl $0, 0(%r8)
    addq $4, %r8
ib_rec_fire__levpad:
    movq 8(%rsp), %rax
    movl %eax, 0(%r8)
    leaq 4(%r8), %r12
    testq %rax, %rax
    je ib_rec_fire__pinpad
    movq 944(%r14), %rax
    movq %rax, 24(%rsp)
    leaq 0(,%r13,4), %rdi
    callq ib_alloc
    movq %rax, %rbx
    movl %ebp, %edi
    movq %rax, %rsi
    movq %r13, %rdx
    callq spine_fill
    movq 8(%rsp), %rax
    movq %rax, 32(%rsp)
ib_rec_fire__pin:
    cmpq $0, 32(%rsp)
    je ib_rec_fire__pinend
    movq 0(%rsp), %rdi
    movl 0(%rbx), %esi
    callq ib_drop_vars
    movl %eax, 0(%r12)
    addq $4, %rbx
    addq $4, %r12
    subq $1, 32(%rsp)
    jmp ib_rec_fire__pin
ib_rec_fire__pinend:
    movq 24(%rsp), %rax
    movq %rax, 944(%r14)
ib_rec_fire__pinpad:
    testq $4, %r12
    je ib_rec_fire__done
    movl $0, 0(%r12)
ib_rec_fire__done:
    movq 16(%rsp), %rax
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_rec_fire__plain:
    xorl %eax, %eax
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_rec_fire__plain0:
    xorl %eax, %eax
    retq
.size ib_rec_fire, .-ib_rec_fire
