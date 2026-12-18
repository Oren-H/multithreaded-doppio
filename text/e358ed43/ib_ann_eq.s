# @function ib_ann_eq

.text
.globl ib_ann_eq
.type ib_ann_eq, @function
ib_ann_eq:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
ib_ann_eq__top:
    movl %ebx, %edi
    movl %ebp, %esi
    callq ib_lvl_eq
    testl %eax, %eax
    jne ib_ann_eq__yes
    cmpb $5, (%r15,%rbp,4)
    jne ib_ann_eq__no
    movl 4(%r15,%rbp,4), %eax
    cmpb $5, (%r15,%rax,4)
    je ib_ann_eq__two
    cmpb $4, (%r15,%rax,4)
    jne ib_ann_eq__no
    movl 12(%r15,%rax,4), %ecx
    cmpq $1, 8(%r15,%rcx,4)
    jne ib_ann_eq__no
    movl 8(%r15,%rax,4), %edi
    cmpl 8444(%r14), %edi
    je ib_ann_eq__one
    cmpl 8448(%r14), %edi
    jne ib_ann_eq__no
ib_ann_eq__one:
    movl $1, %esi
    callq ib_ann_ident
    testl %eax, %eax
    je ib_ann_eq__no
    movl 8(%r15,%rbp,4), %ebp
    jmp ib_ann_eq__top
ib_ann_eq__two:
    movl 4(%r15,%rax,4), %edx
    cmpb $4, (%r15,%rdx,4)
    jne ib_ann_eq__no
    movl 12(%r15,%rdx,4), %ecx
    cmpq $1, 8(%r15,%rcx,4)
    jne ib_ann_eq__no
    movl 8(%r15,%rdx,4), %edi
    cmpl 8436(%r14), %edi
    je ib_ann_eq__two_ok
    cmpl 8440(%r14), %edi
    jne ib_ann_eq__no
ib_ann_eq__two_ok:
    movl $2, %esi
    callq ib_ann_ident
    testl %eax, %eax
    je ib_ann_eq__no
    movl 4(%r15,%rbp,4), %eax
    movl 8(%r15,%rax,4), %ebp
    jmp ib_ann_eq__top
ib_ann_eq__yes:
    movl $1, %eax
    jmp ib_ann_eq__ret
ib_ann_eq__no:
    xorl %eax, %eax
ib_ann_eq__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_ann_eq, .-ib_ann_eq
