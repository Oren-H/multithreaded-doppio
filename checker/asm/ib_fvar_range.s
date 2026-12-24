# @function ib_fvar_range ib_fvr_go
.text
.globl ib_fvar_range
.type ib_fvar_range, @function
ib_fvar_range:
    testb $1, 96(%r14)
    jne ib_fvar_range_b
ib_fvar_range__door:
    movl %edi, %edi
    testl $256, 0(%r15,%rdi,4)
    je ib_fvar_range__zero
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdi
    addl $65536, 3640(%r14)
    jb ib_fvar_range__wrap
ib_fvar_range__go:
    movl 3908(%r14), %eax
    movl %eax, 3912(%r14)
    movl $0, 3908(%r14)
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq ib_fvr_go
    cmpq $0, 3920(%r14)
    je ib_fvar_range__full
    movl 3912(%r14), %ecx
    movl %ecx, 3908(%r14)
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_fvar_range__full:
    movl 3912(%r14), %ecx
    movl %ecx, 3908(%r14)
    subq $1, 96(%r14)
    popq %rdi
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp ib_fvar_range_b
ib_fvar_range__wrap:
    callq bw_clear
    jmp ib_fvar_range__go
ib_fvar_range__zero:
    xorl %eax, %eax
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
    retq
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
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb ib_fvr_go__miss
    ja ib_fvr_go__over
    movl 278921224(%r14,%rcx,8), %eax
    subl $1, %eax
    addq $1, %rax
    retq
ib_fvr_go__miss:
    pushq %rbp
    pushq %r12
    pushq %rcx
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
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb ib_fvr_go__m3
    ja ib_fvr_go__over3
    movl 278921224(%r14,%rcx,8), %eax
    subl $1, %eax
    addq $1, %rax
    retq
ib_fvr_go__m3:
    pushq %rbp
    pushq %r12
    pushq %rcx
    movq %rdi, %rbp
    movl 4(%r15,%rbp,4), %edi
    callq ib_fvr_go
    movq %rax, %r12
    movl 8(%r15,%rbp,4), %edi
    callq ib_fvr_go
    cmpq %r12, %rax
    cmovaq %rax, %r12
ib_fvr_go__write:
    popq %rcx
    movq %r12, %rax
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rbp, %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    popq %r12
    popq %rbp
    retq
ib_fvr_go__over:
    callq wk_look
    testl %eax, %eax
    jne ib_fvr_go__ret
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp ib_fvr_go__miss
ib_fvr_go__over3:
    callq wk_look
    testl %eax, %eax
    jne ib_fvr_go__ret
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    jmp ib_fvr_go__m3
ib_fvr_go__ret:
    retq
.size ib_fvr_go, .-ib_fvr_go
