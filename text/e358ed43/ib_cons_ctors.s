# @function ib_cons_ctors

.text
.globl ib_cons_ctors
.type ib_cons_ctors, @function
ib_cons_ctors:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq 48(%rbx), %rbp
    movl 0(%rbx), %r13d
ib_cons_ctors__mem:
    testq %r13, %r13
    je ib_cons_ctors__done
    movl 16(%rbp), %r12d
    imulq $24, %r12, %r12
    addq 56(%rbx), %r12
    movl 20(%rbp), %eax
    movq %rax, 0(%rsp)
ib_cons_ctors__ctor:
    cmpq $0, 0(%rsp)
    je ib_cons_ctors__next
    movl $64, %edi
    callq ib_alloc
    movq $5, 0(%rax)
    movl 0(%r12), %ecx
    movl %ecx, 8(%rax)
    movl 4(%r12), %ecx
    movl %ecx, 12(%rax)
    movq 16(%r12), %rcx
    movq %rcx, 16(%rax)
    movl 8(%r12), %ecx
    shlq $32, %rcx
    movl 12(%rbx), %edx
    orq %rdx, %rcx
    movq %rcx, 24(%rax)
    movl 0(%rbp), %ecx
    movq %rcx, 32(%rax)
    movq $0, 40(%rax)
    movq $0, 48(%rax)
    movq $0, 56(%rax)
    xorl %edi, %edi
    movq %rax, %rsi
    callq ib_crec_make
    movq %rax, %rdi
    callq ovl_push
    addq $24, %r12
    decq 0(%rsp)
    jmp ib_cons_ctors__ctor
ib_cons_ctors__next:
    addq $40, %rbp
    decq %r13
    jmp ib_cons_ctors__mem
ib_cons_ctors__done:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_cons_ctors, .-ib_cons_ctors
