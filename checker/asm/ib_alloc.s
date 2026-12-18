# @function ib_alloc

.text
.globl ib_alloc
.type ib_alloc, @function
ib_alloc:
    movq 944(%r14), %rax
    movq 952(%r14), %rcx
    subq %rax, %rcx
    cmpq %rdi, %rcx
    jb cl_exhausted
    leaq 7(%rdi), %rcx
    andq $-8, %rcx
    addq %rax, %rcx
    movq %rcx, 944(%r14)
    retq
.size ib_alloc, .-ib_alloc
