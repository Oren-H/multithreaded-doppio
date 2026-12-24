# @function lp_mark
.text
.globl lp_mark
.type lp_mark, @function
lp_mark:
    movq %rsp, %rdx
    cmpq 56(%r14), %rsp
    jb lp_mark__no
    movq %rdi, %rsi
    movl 532(%r14), %r8d
    pushq %rdi
lp_mark__node:
    leal (%rdi,%rdi), %ecx
    andl $131070, %ecx
    cmpl %r8d, 8(%rbx,%rcx,8)
    je lp_mark__same
lp_mark__new:
    subq $1, %r10
    jb lp_mark__no
    movl %r8d, 8(%rbx,%rcx,8)
    movl %edi, 12(%rbx,%rcx,8)
    cmpb $5, (%r15,%rdi,4)
    jne lp_mark__t
lp_mark__two:
    movl 8(%r15,%rdi,4), %ecx
    movl 4(%r15,%rdi,4), %edi
lp_mark__both:
    testl $512, (%r15,%rcx,4)
    jne lp_mark__second
lp_mark__one:
    testl $512, (%r15,%rdi,4)
    jne lp_mark__node
lp_mark__pop:
    popq %rdi
    cmpq %rsi, %rdi
    jne lp_mark__node
    movl $1, %eax
    retq
lp_mark__same:
    cmpl %edi, 12(%rbx,%rcx,8)
    jne lp_mark__new
    jmp lp_mark__pop
lp_mark__second:
    testl $512, (%r15,%rdi,4)
    je lp_mark__only
    cmpq 56(%r14), %rsp
    jb lp_mark__no
    pushq %rcx
    jmp lp_mark__node
lp_mark__only:
    movl %ecx, %edi
    jmp lp_mark__node
lp_mark__t:
    movzbl (%r15,%rdi,4), %eax
    cmpl $6, %eax
    je lp_mark__two
    cmpl $7, %eax
    je lp_mark__two
    cmpl $4, %eax
    je lp_mark__hi
    cmpl $21, %eax
    je lp_mark__list
    cmpl $20, %eax
    je lp_mark__param
    cmpl $18, %eax
    je lp_mark__max
    cmpl $19, %eax
    je lp_mark__max
    cmpl $17, %eax
    je lp_mark__lo
    cmpl $3, %eax
    je lp_mark__lo
    cmpl $11, %eax
    je lp_mark__hi
    cmpl $8, %eax
    je lp_mark__let
    cmpl $2, %eax
    jne cl_exhausted
lp_mark__hi:
    movl 12(%r15,%rdi,4), %edi
    jmp lp_mark__one
lp_mark__lo:
    movl 8(%r15,%rdi,4), %edi
    jmp lp_mark__one
lp_mark__max:
    movl 12(%r15,%rdi,4), %ecx
    movl 8(%r15,%rdi,4), %edi
    jmp lp_mark__both
lp_mark__let:
    movl 24(%r15,%rdi,4), %ecx
    testl $512, (%r15,%rcx,4)
    je lp_mark__max
    cmpq 56(%r14), %rsp
    jb lp_mark__no
    pushq %rcx
    jmp lp_mark__max
lp_mark__param:
    movl 8(%r15,%rdi,4), %eax
    movl (%r12), %ecx
    subq %rcx, %r10
    jb lp_mark__no
lp_mark__scan:
    subq $1, %rcx
    jb lp_mark__no
    cmpl %eax, 4(%r12,%rcx,4)
    jne lp_mark__scan
    jmp lp_mark__pop
lp_mark__list:
    movq 8(%r15,%rdi,4), %rcx
    subq %rcx, %r10
    jb lp_mark__no
    leaq 16(%r15,%rdi,4), %r9
lp_mark__item:
    subq $1, %rcx
    jb lp_mark__pop
    movl (%r9,%rcx,4), %edi
    testl $512, (%r15,%rdi,4)
    je lp_mark__item
    cmpq 56(%r14), %rsp
    jb lp_mark__no
    pushq %rdi
    jmp lp_mark__item
lp_mark__no:
    movq %rdx, %rsp
    xorl %eax, %eax
    retq
.size lp_mark, .-lp_mark
