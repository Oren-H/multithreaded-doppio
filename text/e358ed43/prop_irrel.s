# @function prop_irrel

.text
.globl prop_irrel
.type prop_irrel, @function
prop_irrel:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    callq prop_pw
    movl %eax, %r13d
    cmpl $1, %eax
    je prop_irrel__false
    movl %ebp, %edi
    callq prop_pw
    cmpl $1, %eax
    je prop_irrel__false
    cmpl $2, %r13d
    jne prop_irrel__slow
    cmpl $2, %eax
    jne prop_irrel__slow
    movl $1, %eax
    jmp prop_irrel__ret
prop_irrel__slow:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq proof_irrel
    jmp prop_irrel__ret
prop_irrel__false:
    xorl %eax, %eax
prop_irrel__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size prop_irrel, .-prop_irrel
