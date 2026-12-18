# @function ib_fvar_range ib_fvr_go

.text
.globl ib_fvar_range
.type ib_fvar_range, @function
ib_fvar_range:
    movl %edi, %edi
    testl $256, 0(%r15,%rdi,4)
    je ib_fvar_range__zero
    pushq %rbx
    addl $1, 532(%r14)
    jb ib_fvar_range__wrap
ib_fvar_range__go:
    movq 928(%r14), %rbx
    addq $7340032, %rbx
    callq ib_fvr_go
    popq %rbx
    retq
ib_fvar_range__wrap:
    callq walk_wrap
    jmp ib_fvar_range__go
ib_fvar_range__zero:
    xorl %eax, %eax
    retq
.size ib_fvar_range, .-ib_fvar_range
.globl ib_fvr_go
.type ib_fvr_go, @function
ib_fvr_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je ib_fvr_go__zero
    cmpb $2, %al
    je ib_fvr_go__fvar
    cmpb $5, %al
    je ib_fvr_go__c3
    cmpb $6, %al
    je ib_fvr_go__c3
    cmpb $7, %al
    je ib_fvr_go__c3
    cmpb $8, %al
    je ib_fvr_go__memo
    cmpb $11, %al
    je ib_fvr_go__memo
ib_fvr_go__zero:
    xorl %eax, %eax
    retq
ib_fvr_go__fvar:
    movl 8(%r15,%rdi,4), %eax
    addq $1, %rax
    retq
ib_fvr_go__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_fvr_go__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_fvr_go__miss
    movl 12(%rcx), %eax
    addq $1, %rax
    retq
ib_fvr_go__miss:
    pushq %rbp
    pushq %r12
    subq $8, %rsp
    movq %rdi, %rbp
    cmpb $11, %al
    je ib_fvr_go__proj
    movl 8(%r15,%rbp,4), %edi
    callq ib_fvr_go
    movq %rax, %r12
    movl 12(%r15,%rbp,4), %edi
    callq ib_fvr_go
    cmpq %r12, %rax
    cmovaq %rax, %r12
    cmpb $8, 0(%r15,%rbp,4)
    jne ib_fvr_go__write
    movl 24(%r15,%rbp,4), %edi
    callq ib_fvr_go
    cmpq %r12, %rax
    cmovaq %rax, %r12
    jmp ib_fvr_go__write
ib_fvr_go__proj:
    movl 12(%r15,%rbp,4), %edi
    callq ib_fvr_go
    movq %rax, %r12
    jmp ib_fvr_go__write
ib_fvr_go__c3:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_fvr_go__m3
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_fvr_go__m3
    movl 12(%rcx), %eax
    addq $1, %rax
    retq
ib_fvr_go__m3:
    pushq %rbp
    pushq %r12
    subq $8, %rsp
    movq %rdi, %rbp
    movl 4(%r15,%rbp,4), %edi
    callq ib_fvr_go
    movq %rax, %r12
    movl 8(%r15,%rbp,4), %edi
    callq ib_fvr_go
    cmpq %r12, %rax
    cmovaq %rax, %r12
ib_fvr_go__write:
    movabsq $11400714819323198485, %rcx
    imulq %rbp, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    movq %rbp, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    leaq -1(%r12), %rdx
    movl %edx, 12(%rcx)
    movq %r12, %rax
    addq $8, %rsp
    popq %r12
    popq %rbp
    retq
.size ib_fvr_go, .-ib_fvr_go
