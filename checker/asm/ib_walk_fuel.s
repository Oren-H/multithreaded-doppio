# @function ib_walk_fuel ib_depth ib_depth_go

.text
.globl ib_walk_fuel
.type ib_walk_fuel, @function
ib_walk_fuel:
    subq $8, %rsp
    callq ib_depth
    addq $8, %rsp
    movl %eax, %eax
    addq $1024, %rax
    retq
.size ib_walk_fuel, .-ib_walk_fuel
.globl ib_depth
.type ib_depth, @function
ib_depth:
    addl $1, 532(%r14)
    jb ib_depth__wrap
ib_depth__run:
    subq $8, %rsp
    callq ib_depth_go
    addq $8, %rsp
    retq
ib_depth__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp ib_depth__run
.size ib_depth, .-ib_depth
.globl ib_depth_go
.type ib_depth_go, @function
ib_depth_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    je ib_depth_go__memo
    cmpb $6, %al
    je ib_depth_go__memo
    cmpb $7, %al
    je ib_depth_go__memo
    cmpb $8, %al
    je ib_depth_go__memo
    cmpb $11, %al
    je ib_depth_go__memo
    movl $1, %eax
    retq
ib_depth_go__memo:
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $9437184, %rcx
    cmpq %rdi, 0(%rcx)
    jne ib_depth_go__miss
    movl 532(%r14), %edx
    cmpl %edx, 8(%rcx)
    jne ib_depth_go__miss
    movl 12(%rcx), %eax
    retq
ib_depth_go__miss:
    pushq %rdi
    pushq %rcx
    pushq %r12
    cmpb $8, %al
    je ib_depth_go__let
    cmpb $11, %al
    je ib_depth_go__proj
    movl 4(%r15,%rdi,4), %edi
    callq ib_depth_go
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    callq ib_depth_go
    jmp ib_depth_go__max1
ib_depth_go__let:
    movl 8(%r15,%rdi,4), %edi
    callq ib_depth_go
    movl %eax, %r12d
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq ib_depth_go
    cmpl %r12d, %eax
    jb ib_depth_go__let_b
    movl %eax, %r12d
ib_depth_go__let_b:
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq ib_depth_go
ib_depth_go__max1:
    cmpl %r12d, %eax
    jae ib_depth_go__inc
    movl %r12d, %eax
ib_depth_go__inc:
    addl $1, %eax
    jmp ib_depth_go__put
ib_depth_go__proj:
    movl 12(%r15,%rdi,4), %edi
    callq ib_depth_go
    addl $1, %eax
ib_depth_go__put:
    popq %r12
    popq %rcx
    popq %rdi
    movq %rdi, 0(%rcx)
    movl 532(%r14), %edx
    movl %edx, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
.size ib_depth_go, .-ib_depth_go
