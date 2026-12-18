# @function wscoped wscoped_go

.text
.globl wscoped
.type wscoped, @function
wscoped:
    testl $256, 0(%r15,%rsi,4)
    je wscoped__true
    addl $1, 532(%r14)
    jb wscoped__wrap
wscoped__run:
    movq %rdi, %rax
    movl %esi, %edi
    movq %rax, %rsi
    subq $8, %rsp
    callq wscoped_go
    addq $8, %rsp
    retq
wscoped__true:
    movl $1, %eax
    retq
wscoped__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp wscoped__run
.size wscoped, .-wscoped
.globl wscoped_go
.type wscoped_go, @function
wscoped_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
wscoped_go__loop:
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je wscoped_go__fvar
    cmpb $11, %al
    je wscoped_go__proj
    movabsq $-9223372036854775808, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $3145728, %rcx
    cmpq %rdx, 0(%rcx)
    jne wscoped_go__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 8(%rcx)
    jne wscoped_go__miss
    movl 12(%rcx), %r9d
    cmpq %rsi, %r9
    jbe wscoped_go__true
wscoped_go__miss:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    cmpb $8, %al
    je wscoped_go__let
    cmpb $5, %al
    je wscoped_go__two
    cmpb $6, %al
    je wscoped_go__two
    cmpb $7, %al
    jne wscoped_go__out1
wscoped_go__two:
    movl 4(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je wscoped_go__two_b
    movq %rbp, %rsi
    callq wscoped_go
    testl %eax, %eax
    je wscoped_go__out0
wscoped_go__two_b:
    movl 8(%r15,%rbx,4), %edi
wscoped_go__last:
    testl $256, 0(%r15,%rdi,4)
    je wscoped_go__out1
    movq %rbp, %rsi
    callq wscoped_go
    testl %eax, %eax
    je wscoped_go__out0
wscoped_go__out1:
    movq %rbp, %r8
    addq $8, %rsp
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %r8, %r9
    shrq $32, %r9
    jne wscoped_go__true
    movq %rdx, 0(%rcx)
    movl 532(%r14), %r9d
    movl %r9d, 8(%rcx)
    movl %r8d, 12(%rcx)
wscoped_go__true:
    movl $1, %eax
    retq
wscoped_go__out0:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    addq $16, %rsp
wscoped_go__false:
    xorl %eax, %eax
    retq
wscoped_go__let:
    movl 8(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je wscoped_go__let_v
    movq %rbp, %rsi
    callq wscoped_go
    testl %eax, %eax
    je wscoped_go__out0
wscoped_go__let_v:
    movl 12(%r15,%rbx,4), %edi
    testl $256, 0(%r15,%rdi,4)
    je wscoped_go__let_b
    movq %rbp, %rsi
    callq wscoped_go
    testl %eax, %eax
    je wscoped_go__out0
wscoped_go__let_b:
    movl 24(%r15,%rbx,4), %edi
    jmp wscoped_go__last
wscoped_go__fvar:
    movl 8(%r15,%rdi,4), %ecx
    cmpq %rsi, %rcx
    jae wscoped_go__false
    movq %rcx, %rsi
    movl 12(%r15,%rdi,4), %edi
    testl $256, 0(%r15,%rdi,4)
    jne wscoped_go__loop
    jmp wscoped_go__true
wscoped_go__proj:
    movl 12(%r15,%rdi,4), %edi
    testl $256, 0(%r15,%rdi,4)
    jne wscoped_go__loop
    jmp wscoped_go__true
.size wscoped_go, .-wscoped_go
