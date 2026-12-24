# @function ib_nest_occ ib_nest_occ_go
.text
.globl ib_nest_occ
.type ib_nest_occ, @function
ib_nest_occ:
    testb $1, 96(%r14)
    jne ib_nest_occ_b
ib_nest_occ__door:
    addl $65536, 3640(%r14)
    jb ib_nest_occ__wrap
ib_nest_occ__run:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %rcx
    pushq %r8
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
    movl %r8d, %edi
    movl 3908(%r14), %eax
    pushq %rax
    movl $0, 3908(%r14)
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq ib_nest_occ_go
    cmpq $0, 3920(%r14)
    je ib_nest_occ__full
    popq %rcx
    movl %ecx, 3908(%r14)
    addq $48, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_nest_occ__full:
    popq %rcx
    movl %ecx, 3908(%r14)
    subq $1, 96(%r14)
    addq $8, %rsp
    popq %r8
    popq %rcx
    popq %rdx
    popq %rsi
    popq %rdi
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp ib_nest_occ_b
ib_nest_occ__wrap:
    subq $8, %rsp
    callq bw_clear
    addq $8, %rsp
    jmp ib_nest_occ__run
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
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
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb ib_nest_occ_go__miss
    ja ib_nest_occ_go__over
    movl 278921224(%r14,%rcx,8), %eax
    subl $1, %eax
    retq
ib_nest_occ_go__miss:
    pushq %rdx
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
    movl 16(%rsp), %edi
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    jmp ib_nest_occ_go__put
ib_nest_occ_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    testl %eax, %eax
    jne ib_nest_occ_go__put
    movl 16(%rsp), %edi
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    testl %eax, %eax
    jne ib_nest_occ_go__put
    movl 16(%rsp), %edi
    movl 24(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
    jmp ib_nest_occ_go__put
ib_nest_occ_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_nest_occ_go
ib_nest_occ_go__put:
    addq $8, %rsp
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    leal 1(%rax), %edx
    movl %edx, 278921224(%r14,%rcx,8)
    retq
ib_nest_occ_go__over:
    callq wk_look
    testl %eax, %eax
    je ib_nest_occ_go__again
    subl $1, %eax
    retq
ib_nest_occ_go__again:
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp ib_nest_occ_go__miss
.size ib_nest_occ_go, .-ib_nest_occ_go
