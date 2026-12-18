# @function ib_mentions_any ib_mentions_const ib_mentions_any_go

.text
.globl ib_mentions_any
.type ib_mentions_any, @function
ib_mentions_any:
    addl $1, 532(%r14)
    jb ib_mentions_any__wrap
ib_mentions_any__run:
    pushq %rbx
    pushq %rbp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %edi
    subq $8, %rsp
    callq ib_mentions_any_go
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
ib_mentions_any__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_mentions_any__run
.size ib_mentions_any, .-ib_mentions_any
.globl ib_mentions_const
.type ib_mentions_const, @function
ib_mentions_const:
    subq $8, %rsp
    movl %edi, (%rsp)
    movq %rsi, %rdx
    movq %rsp, %rdi
    movl $1, %esi
    callq ib_mentions_any
    addq $8, %rsp
    retq
.size ib_mentions_const, .-ib_mentions_const
.globl ib_mentions_any_go
.type ib_mentions_any_go, @function
ib_mentions_any_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $4, %al
    je ib_mentions_any_go__const
    cmpb $2, %al
    je ib_mentions_any_go__memo
    cmpb $5, %al
    je ib_mentions_any_go__memo
    cmpb $6, %al
    je ib_mentions_any_go__memo
    cmpb $7, %al
    je ib_mentions_any_go__memo
    cmpb $8, %al
    je ib_mentions_any_go__memo
    cmpb $11, %al
    je ib_mentions_any_go__memo
    xorl %eax, %eax
    retq
ib_mentions_any_go__const:
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    subq $8, %rsp
    callq lps_has
    addq $8, %rsp
    retq
ib_mentions_any_go__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $1048576, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_mentions_any_go__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_mentions_any_go__miss
    movl 12(%rcx), %eax
    retq
ib_mentions_any_go__miss:
    pushq %rdi
    pushq %rcx
    pushq %r12
    cmpb $2, %al
    je ib_mentions_any_go__fvar
    cmpb $8, %al
    je ib_mentions_any_go__let
    cmpb $11, %al
    je ib_mentions_any_go__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    orl %r12d, %eax
    jmp ib_mentions_any_go__put
ib_mentions_any_go__fvar:
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    jmp ib_mentions_any_go__put
ib_mentions_any_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    orl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    orl %r12d, %eax
    jmp ib_mentions_any_go__put
ib_mentions_any_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_mentions_any_go
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq lps_has
    orl %r12d, %eax
ib_mentions_any_go__put:
    popq %r12
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_mentions_any_go, .-ib_mentions_any_go
