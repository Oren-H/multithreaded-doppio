# @function ib_large_elim_allowed

.text
.globl ib_large_elim_allowed
.type ib_large_elim_allowed, @function
ib_large_elim_allowed:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movl %esi, %ebp
    movl 20(%rdi), %edi
    callq lvl_zeroness
    testl %eax, %eax
    je ib_large_elim_allowed__yes
    testl %ebp, %ebp
    jne ib_large_elim_allowed__no
    movl 24(%rbx), %eax
    testl $1, %eax
    je ib_large_elim_allowed__no
    cmpl $1, 0(%rbx)
    jne ib_large_elim_allowed__no
    cmpl $1, 4(%rbx)
    ja ib_large_elim_allowed__no
ib_large_elim_allowed__yes:
    movl $1, %eax
    jmp ib_large_elim_allowed__ret
ib_large_elim_allowed__no:
    xorl %eax, %eax
ib_large_elim_allowed__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_large_elim_allowed, .-ib_large_elim_allowed
