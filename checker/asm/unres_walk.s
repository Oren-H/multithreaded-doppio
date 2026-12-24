# @function unres_walk uw_go
.text
.globl unres_walk
.type unres_walk, @function
unres_walk:
    movq %rsp, %rbx
    movl $0, 3908(%r14)
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, (%rsp)
    movl %edi, %ebp
    xorl %r12d, %r12d
    cmpq $0, 536(%r14)
    sete %r12b
    movl $2, %edi
    callq lit_ok
    testl %eax, %eax
    jne unres_walk__sorry
unres_walk__str:
    addl $65536, 3640(%r14)
    jb unres_walk__wrap1
unres_walk__go1:
    xorl %r13d, %r13d
    movq %rbp, %rdi
    callq uw_go
    testl %eax, %eax
    je cl_decline
unres_walk__sorry:
    addl $65536, 3640(%r14)
    jb unres_walk__wrap2
unres_walk__go2:
    movl $0, 3908(%r14)
    movl 8288(%r14), %r13d
    movq %rbp, %rdi
    callq uw_go
    testl %eax, %eax
    je cl_decline
    jmp cl_reject
unres_walk__wrap1:
    callq bw_clear
    jmp unres_walk__go1
unres_walk__wrap2:
    callq bw_clear
    jmp unres_walk__go2
unres_walk__full:
    movl -40(%rbx), %edi
    movq %rbx, %rsp
    jmp unres_class
.size unres_walk, .-unres_walk
.globl uw_go
.type uw_go, @function
uw_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    je uw_go__c3
    cmpb $4, %al
    je uw_go__const
    cmpb $6, %al
    je uw_go__c3
    cmpb $7, %al
    je uw_go__c3
    cmpb $1, %al
    je uw_go__one
    cmpb $3, %al
    je uw_go__one
    cmpb $2, %al
    je uw_go__compound
    cmpb $8, %al
    je uw_go__compound
    cmpb $11, %al
    je uw_go__compound
    cmpb $9, %al
    je uw_go__one
    cmpb $10, %al
    je uw_go__strlit
    jmp cl_exhausted
uw_go__one:
    movl $1, %eax
    retq
uw_go__const:
    movl 8(%r15,%rdi,4), %ecx
    xorl %eax, %eax
    cmpl %r13d, %ecx
    setne %al
    retq
uw_go__strlit:
    cmpl $0, 12(%r15,%rdi,4)
    jne uw_go__one
    xorl %eax, %eax
    testl %r13d, %r13d
    setne %al
    retq
uw_go__compound:
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je uw_go__one
    ja uw_go__over
uw_go__miss:
    shlq $32, %rcx
    orq %rcx, %rbp
    pushq %rbp
    movq %rdi, %rbp
    cmpb $2, %al
    je uw_go__second
    cmpb $11, %al
    je uw_go__proj
    movl 8(%r15,%rbp,4), %edi
    callq uw_go
    testl %eax, %eax
    je uw_go__pop
uw_go__second:
    movl 12(%r15,%rbp,4), %edi
    callq uw_go
    testl %eax, %eax
    je uw_go__pop
    cmpb $8, 0(%r15,%rbp,4)
    jne uw_go__mark
    movl 24(%r15,%rbp,4), %edi
    callq uw_go
    testl %eax, %eax
    je uw_go__pop
    jmp uw_go__mark
uw_go__c3:
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je uw_go__one
    ja uw_go__over3
uw_go__m3:
    shlq $32, %rcx
    orq %rcx, %rbp
    pushq %rbp
    movq %rdi, %rbp
    movl 4(%r15,%rbp,4), %edi
    callq uw_go
    testl %eax, %eax
    je uw_go__pop
    movl 8(%r15,%rbp,4), %edi
    callq uw_go
    testl %eax, %eax
    je uw_go__pop
uw_go__mark:
    movq (%rsp), %rcx
    sarq $32, %rcx
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rbp, %rdx
    movl $1, %eax
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
uw_go__pop:
    popq %rbp
    movl %ebp, %ebp
    retq
uw_go__over:
    callq wk_look
    testl %eax, %eax
    jne uw_go__one
    cmpl $-1, 3908(%r14)
    jae unres_walk__full
    movl 0(%r15,%rdi,4), %eax
    jmp uw_go__miss
uw_go__over3:
    callq wk_look
    testl %eax, %eax
    jne uw_go__one
    cmpl $-1, 3908(%r14)
    jae unres_walk__full
    jmp uw_go__m3
uw_go__proj:
    xorl %eax, %eax
    cmpl %r13d, 8(%r15,%rbp,4)
    je uw_go__pop
    jmp uw_go__second
.size uw_go, .-uw_go
