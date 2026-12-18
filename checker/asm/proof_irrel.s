# @function proof_irrel

.text
.globl proof_irrel
.type proof_irrel, @function
proof_irrel:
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
    movl $1, %esi
    callq infer
    movl %eax, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $3, 0(%r15,%rax,4)
    jne proof_irrel__false
    movl 8(%r15,%rax,4), %edi
    movl 8456(%r14), %esi
    callq lvl_equiv
    cmpl $2, %eax
    je cl_decline
    movl %eax, %r13d
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $3, 0(%r15,%rax,4)
    jne proof_irrel__false
    movl 8(%r15,%rax,4), %edi
    movl 8456(%r14), %esi
    callq lvl_equiv
    cmpl $2, %eax
    je cl_decline
    andl %r13d, %eax
    jmp proof_irrel__ret
proof_irrel__false:
    xorl %eax, %eax
proof_irrel__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size proof_irrel, .-proof_irrel
