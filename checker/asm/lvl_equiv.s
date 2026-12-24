# @function lvl_equiv
.text
.globl lvl_equiv
.type lvl_equiv, @function
lvl_equiv:
    cmpl %esi, %edi
    je lvl_equiv__same
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    callq leqv_get
    subl $1, %eax
    jae lvl_equiv__out
    movl %ebx, %edi
    callq lvl_simplify
    movl %eax, %r12d
    movl %ebp, %edi
    callq lvl_simplify
    movl %eax, %r13d
    movl $1, %edx
    cmpl %r12d, %r13d
    je lvl_equiv__put
    movl %r12d, %edi
    movl %r13d, %esi
    callq lvl_flat
    testl %eax, %eax
    jne lvl_equiv__form
    movl %r12d, %edi
    movl %r13d, %esi
    callq lvl_nf
    testl %eax, %eax
    je lvl_equiv__split
lvl_equiv__form:
    xorl %edx, %edx
    cmpl $7, %eax
    sete %dl
    jmp lvl_equiv__put
lvl_equiv__split:
    movl %r12d, %edi
    movl %r13d, %esi
    xorl %edx, %edx
    movl $10000, %ecx
    callq lvl_leq_split
    cmpl $1, %eax
    ja lvl_equiv__out
    movl %eax, %edx
    jne lvl_equiv__put
    movl %r13d, %edi
    movl %r12d, %esi
    xorl %edx, %edx
    movl $10000, %ecx
    callq lvl_leq_split
    cmpl $1, %eax
    ja lvl_equiv__out
    movl %eax, %edx
lvl_equiv__put:
    movl %edx, %r12d
    movl %ebx, %edi
    movl %ebp, %esi
    callq leqv_put
    movl %r12d, %eax
lvl_equiv__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
lvl_equiv__same:
    movl $1, %eax
    retq
.size lvl_equiv, .-lvl_equiv
