# @function rec_eta_cert

.text
.globl rec_eta_cert
.type rec_eta_cert, @function
rec_eta_cert:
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
    callq spine_len
    movzbl (%r15,%rdx,4), %ecx
    cmpl $6, %ecx
    je rec_eta_cert__no
    cmpl $8, %ecx
    je rec_eta_cert__no
    cmpl $1, %ecx
    je rec_eta_cert__no
    movl %ebp, %edi
    callq spine_len
    cmpb $4, (%r15,%rdx,4)
    jne rec_eta_cert__no
    movq %rax, %r13
    movl 8(%r15,%rdx,4), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $6, 0(%rax)
    jne rec_eta_cert__no
    movl 24(%rax), %ecx
    cmpq %rcx, %r13
    ja rec_eta_cert__no
    subq %r13, %rcx
    addq $1, %rcx
    movq %rcx, %r13
    testl $256, 0(%rax)
    jne rec_eta_cert__go
    cmpl $1, 32(%rax)
    jne rec_eta_cert__no
    movl 36(%rax), %ecx
    leaq (%rdx,%rcx,8), %rcx
    movl 0(%rcx), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $5, 0(%rax)
    jne rec_eta_cert__no
    movl 20(%rax), %edi
    callq env_find
    testq %rax, %rax
    je rec_eta_cert__no
    cmpb $4, 0(%rax)
    jne rec_eta_cert__no
    testl $65536, 0(%rax)
    je rec_eta_cert__no
rec_eta_cert__go:
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %ebp, %edi
    movl %eax, %esi
    movq %r13, %rdx
    movq %r12, %rcx
    callq rec_eta_tele
    testq %rax, %rax
    je rec_eta_cert__no
    movl %ebx, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp rec_eta_cert__ret
rec_eta_cert__no:
    xorl %eax, %eax
rec_eta_cert__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size rec_eta_cert, .-rec_eta_cert
