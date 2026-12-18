# @function ib_nest_occ ib_nest_occ_go

.text
.globl ib_nest_occ
.type ib_nest_occ, @function
ib_nest_occ:
    addl $1, 532(%r14)
    jb ib_nest_occ__wrap
ib_nest_occ__run:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
    movl %r8d, %edi
    subq $8, %rsp
    callq ib_nest_occ_go
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_nest_occ__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_nest_occ__run
.size ib_nest_occ, .-ib_nest_occ
.globl ib_nest_occ_go
.type ib_nest_occ_go, @function
ib_nest_occ_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $2, %al
    je ib_nest_occ_go__fvar
    cmpb $4, %al
    je ib_nest_occ_go__const
    cmpb $5, %al
    je ib_nest_occ_go__memo
    cmpb $6, %al
    je ib_nest_occ_go__memo
    cmpb $7, %al
    je ib_nest_occ_go__memo
    cmpb $8, %al
    je ib_nest_occ_go__memo
    cmpb $11, %al
    je ib_nest_occ_go__memo
    xorl %eax, %eax
    retq
ib_nest_occ_go__fvar:
    movl 8(%r15,%rdi,4), %ecx
    xorl %eax, %eax
    cmpq %r12, %rcx
    jb ib_nest_occ_go__ret
    cmpq %r13, %rcx
    jae ib_nest_occ_go__ret
    movl $1, %eax
ib_nest_occ_go__ret:
    retq
ib_nest_occ_go__const:
    movl 8(%r15,%rdi,4), %edx
    movq %rbx, %rdi
    movq %rbp, %rsi
    subq $8, %rsp
    callq lps_has
    addq $8, %rsp
    retq
ib_nest_occ_go__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $8388608, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_nest_occ_go__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_nest_occ_go__miss
    movl 12(%rcx), %eax
    retq
ib_nest_occ_go__miss:
    pushq %rdi
    pushq %rcx
    subq $8, %rsp
    cmpb $8, %al
    je ib_nest_occ_go__let
    cmpb $11, %al
    je ib_nest_occ_go__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    testl %eax, %eax
    jne ib_nest_occ_go__put
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    jmp ib_nest_occ_go__put
ib_nest_occ_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    testl %eax, %eax
    jne ib_nest_occ_go__put
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    testl %eax, %eax
    jne ib_nest_occ_go__put
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    jmp ib_nest_occ_go__put
ib_nest_occ_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
ib_nest_occ_go__put:
    addq $8, %rsp
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_nest_occ_go, .-ib_nest_occ_go
