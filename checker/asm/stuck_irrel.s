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
    movl %edi, %eax
    xorl %edx, %edx
stuck_irrel__side:
    xorl %ecx, %ecx
stuck_irrel__arg:
    cmpb $5, (%r15,%rax,4)
    jne stuck_irrel__head
    movl 4(%r15,%rax,4), %eax
    addq $1, %rcx
    jmp stuck_irrel__arg
stuck_irrel__head:
    cmpb $4, (%r15,%rax,4)
    jne stuck_irrel__ask
    movl 8(%r15,%rax,4), %r8d
    movl 16(%r15,%r8,4), %r8d
    testl %r8d, %r8d
    je stuck_irrel__ask
    movq 1248(%r14), %r9
    leaq (%r9,%r8,8), %r8
    cmpb $5, (%r8)
    jne stuck_irrel__ask
    movl 24(%r8), %r10d
    movl 28(%r8), %r11d
    addq %r11, %r10
    cmpq %r10, %rcx
    jne stuck_irrel__ask
    movl 12(%r15,%rax,4), %r10d
    movl 12(%r8), %r11d
    movl (%r9,%r11,8), %r11d
    cmpq %r11, 8(%r15,%r10,4)
    jne stuck_irrel__ask
    movl 20(%r8), %r10d
    movl 16(%r15,%r10,4), %r10d
    testl %r10d, %r10d
    je stuck_irrel__ask
    movl (%r9,%r10,8), %r10d
    andl $196863, %r10d
    cmpl $131076, %r10d
    jne stuck_irrel__ask
    movl %ebp, %eax
    addl $1, %edx
    cmpl $1, %edx
    je stuck_irrel__side
    xorl %eax, %eax
    jmp stuck_irrel__ret
stuck_irrel__ask:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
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
