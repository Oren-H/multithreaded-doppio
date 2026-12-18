# @function ib_with_sort

.text
.globl ib_with_sort
.type ib_with_sort, @function
ib_with_sort:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl %esi, %ebp
    movl $72, %edi
    callq ib_alloc
    movq %rax, %r12
    xorl %ecx, %ecx
ib_with_sort__copy:
    movq (%rbx,%rcx,8), %rax
    movq %rax, (%r12,%rcx,8)
    addq $1, %rcx
    cmpq $9, %rcx
    jb ib_with_sort__copy
    callq st_mk_lzero
    movl %eax, %esi
    movl %ebp, %edi
    callq lvl_equiv
    movl $2, %ecx
    movl %ecx, %edx
    notl %ecx
    andl 24(%r12), %ecx
    orl %ecx, %edx
    cmpl $1, %eax
    cmovnel %ecx, %edx
    movl %edx, 24(%r12)
    movl %ebp, 20(%r12)
    movq %r12, %rax
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_with_sort, .-ib_with_sort
