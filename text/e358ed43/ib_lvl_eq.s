# @function ib_lvl_eq

.text
.globl ib_lvl_eq
.type ib_lvl_eq, @function
ib_lvl_eq:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
ib_lvl_eq__top:
    cmpl %ebp, %ebx
    je ib_lvl_eq__yes
    movzbl (%r15,%rbx,4), %eax
    cmpb %al, (%r15,%rbp,4)
    jne ib_lvl_eq__no
    cmpl $5, %eax
    je ib_lvl_eq__bin
    cmpl $7, %eax
    je ib_lvl_eq__bin
    cmpl $6, %eax
    je ib_lvl_eq__bin
    cmpl $4, %eax
    je ib_lvl_eq__const
    cmpl $3, %eax
    je ib_lvl_eq__sort
    cmpl $8, %eax
    je ib_lvl_eq__let
    cmpl $11, %eax
    je ib_lvl_eq__proj
    jmp ib_lvl_eq__no
ib_lvl_eq__bin:
    movl 4(%r15,%rbx,4), %edi
    movl 4(%r15,%rbp,4), %esi
    movl 8(%r15,%rbx,4), %ebx
    movl 8(%r15,%rbp,4), %ebp
    callq ib_lvl_eq
    testl %eax, %eax
    je ib_lvl_eq__no
    jmp ib_lvl_eq__top
ib_lvl_eq__let:
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rbp,4), %esi
    callq ib_lvl_eq
    testl %eax, %eax
    je ib_lvl_eq__no
    movl 12(%r15,%rbx,4), %edi
    movl 12(%r15,%rbp,4), %esi
    callq ib_lvl_eq
    testl %eax, %eax
    je ib_lvl_eq__no
    movl 24(%r15,%rbx,4), %ebx
    movl 24(%r15,%rbp,4), %ebp
    jmp ib_lvl_eq__top
ib_lvl_eq__proj:
    movl 8(%r15,%rbx,4), %eax
    cmpl 8(%r15,%rbp,4), %eax
    jne ib_lvl_eq__no
    movq 24(%r15,%rbx,4), %rax
    cmpq 24(%r15,%rbp,4), %rax
    jne ib_lvl_eq__no
    movl 12(%r15,%rbx,4), %ebx
    movl 12(%r15,%rbp,4), %ebp
    jmp ib_lvl_eq__top
ib_lvl_eq__sort:
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rbp,4), %esi
    callq lvl_equiv
    cmpl $1, %eax
    je ib_lvl_eq__yes
    jmp ib_lvl_eq__no
ib_lvl_eq__const:
    movl 8(%r15,%rbx,4), %eax
    cmpl 8(%r15,%rbp,4), %eax
    jne ib_lvl_eq__no
    movl 12(%r15,%rbx,4), %edi
    movl 12(%r15,%rbp,4), %esi
    callq lvl_equiv_list
    cmpl $1, %eax
    je ib_lvl_eq__yes
    jmp ib_lvl_eq__no
ib_lvl_eq__yes:
    movl $1, %eax
    jmp ib_lvl_eq__ret
ib_lvl_eq__no:
    xorl %eax, %eax
ib_lvl_eq__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_lvl_eq, .-ib_lvl_eq
