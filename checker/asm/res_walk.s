# @function res_walk res_walk_set
.text
.globl res_walk
.type res_walk, @function
res_walk:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl $1, %eax
    testl $1024, (%r15,%rdi,4)
    je res_walk__yes0
    movq %rsp, %rdx
    jmp res_walk_set
res_walk__yes0:
    retq
.size res_walk, .-res_walk
.globl res_walk_set
.type res_walk_set, @function
res_walk_set:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl (%r15,%rdi,4), %ecx
    cmpl $5, %ecx
    jne res_walk_set__t0
res_walk_set__two:
    pushq %rdi
    movl 4(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__k1
    callq res_walk_set
res_walk_set__k1:
    movq 0(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__mark
    callq res_walk_set
res_walk_set__mark:
    popq %rdi
res_walk_set__leaf:
    andb $-5, 1(%r15,%rdi,4)
    retq
    retq
    retq
res_walk_set__t0:
    cmpl $4, %ecx
    je res_walk_set__const
    cmpl $6, %ecx
    je res_walk_set__two
    cmpl $7, %ecx
    je res_walk_set__two
    cmpl $2, %ecx
    je res_walk_set__fvar
    cmpl $11, %ecx
    je res_walk_set__proj
    cmpl $8, %ecx
    je res_walk_set__let
    cmpl $9, %ecx
    je res_walk_set__nat
    cmpl $10, %ecx
    je res_walk_set__str
    cmpl $1, %ecx
    je res_walk_set__leaf
    cmpl $3, %ecx
    je res_walk_set__leaf
    jmp cl_exhausted
res_walk_set__const:
    movl 8(%r15,%rdi,4), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    jne res_walk_set__leaf
res_walk_set__no:
    movq %rdx, %rsp
    xorl %eax, %eax
    retq
res_walk_set__proj:
    movl 8(%r15,%rdi,4), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je res_walk_set__no
res_walk_set__fvar:
    pushq %rdi
    movl 12(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__mark
    callq res_walk_set
    jmp res_walk_set__mark
res_walk_set__let:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__l1
    callq res_walk_set
res_walk_set__l1:
    movq 0(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__l2
    callq res_walk_set
res_walk_set__l2:
    movq 0(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    testl $1024, (%r15,%rdi,4)
    je res_walk_set__mark
    callq res_walk_set
    jmp res_walk_set__mark
res_walk_set__nat:
    testl $1, 704(%r14)
    je res_walk_set__no
    jmp res_walk_set__leaf
res_walk_set__str:
    movl 12(%r15,%rdi,4), %ecx
    leal 2(%rcx,%rcx), %ecx
    testl %ecx, 704(%r14)
    je res_walk_set__no
    jmp res_walk_set__leaf
.size res_walk_set, .-res_walk_set
