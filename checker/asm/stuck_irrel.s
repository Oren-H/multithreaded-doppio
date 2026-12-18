# @function stuck_irrel

.text
.globl stuck_irrel
.type stuck_irrel, @function
stuck_irrel:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    callq rec_eta_cert
    testl %eax, %eax
    jne stuck_irrel__true
    movl %ebp, %edi
    movl %ebx, %esi
    movq %r12, %rdx
    callq rec_eta_cert
    testl %eax, %eax
    jne stuck_irrel__true
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq struct_eta_cert
    testl %eax, %eax
    jne stuck_irrel__true
    movl %ebp, %edi
    movl %ebx, %esi
    movq %r12, %rdx
    callq struct_eta_cert
    testl %eax, %eax
    jne stuck_irrel__true
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq struct_unit_cert
    testl %eax, %eax
    jne stuck_irrel__true
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq proof_irrel
    jmp stuck_irrel__ret
stuck_irrel__true:
    movl $1, %eax
stuck_irrel__ret:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size stuck_irrel, .-stuck_irrel
