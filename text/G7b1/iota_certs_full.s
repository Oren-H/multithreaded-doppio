# @function iota_certs_full
.text
.globl iota_certs_full
.type iota_certs_full, @function
iota_certs_full:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rcx, 0(%rsp)
    movl %edi, %edi
    movq %rdi, 8(%rsp)
    movq %rsi, %rbx
    movq %rdx, %rbp
    xorl %r12d, %r12d
    xorl %r13d, %r13d
iota_certs_full__loop:
    cmpq %rbp, %r12
    je iota_certs_full__true
    movq 8(%rsp), %rax
    movzbl 0(%r15,%rax,8), %ecx
    cmpl $7, %ecx
    jne iota_certs_full__notpi
    movl 12(%r15,%rax,8), %edx
    movq %rdx, 8(%rsp)
    movl 8(%r15,%rax,8), %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    movl %eax, %eax
    movq %rax, 16(%rsp)
    movl (%rbx,%r12,4), %edi
    xorl %esi, %esi
    movq 0(%rsp), %rdx
    callq infer
    movl %eax, %edi
    movq 16(%rsp), %rsi
    movq 0(%rsp), %rdx
    callq defeq
    testl %eax, %eax
    je iota_certs_full__false
    addq $1, %r12
    jmp iota_certs_full__loop
iota_certs_full__notpi:
    cmpl $1, %ecx
    jne iota_certs_full__false
    cmpq %r13, %r12
    je iota_certs_full__false
    movl %eax, %edi
    leaq (%rbx,%r12,4), %rsi
    movq %r12, %rdx
    subq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_list
    movl %eax, %eax
    movq %rax, 8(%rsp)
    movq %r12, %r13
    jmp iota_certs_full__loop
iota_certs_full__true:
    movl $1, %eax
    jmp iota_certs_full__out
iota_certs_full__false:
    xorl %eax, %eax
iota_certs_full__out:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size iota_certs_full, .-iota_certs_full
