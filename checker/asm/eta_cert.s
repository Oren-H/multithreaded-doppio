# @function eta_cert
.text
.globl eta_cert
.type eta_cert, @function
eta_cert:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movl %edx, %r12d
    movq %rcx, %r13
    movl %r12d, %edx
eta_cert__hd:
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $5, %ecx
    jne eta_cert__hd_end
    movl 4(%r15,%rdx,4), %edx
    jmp eta_cert__hd
eta_cert__hd_end:
    cmpl $6, %ecx
    je eta_cert__false
    cmpl $8, %ecx
    je eta_cert__false
    cmpl $1, %ecx
    je eta_cert__false
    movl %r12d, %edi
    movl $1, %esi
    movq %r13, %rdx
    callq infer
    movl %eax, %edi
    movq %r13, %rsi
    callq whnf
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne eta_cert__false
    movl 8(%r15,%rax,4), %ecx
    movq %rcx, 0(%rsp)
    movl 4(%r15,%rax,4), %edi
    movl %ebx, %esi
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je eta_cert__false
    movq %r13, %rdi
    movl %ebx, %esi
    xorl %edx, %edx
    callq ctx_open
    movq %rax, 8(%rsp)
    movl %ebp, %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %ebp
    movl %r12d, %edi
    movq 8(%rsp), %rsi
    callq st_mk_app
    movl %ebp, %edi
    movl %eax, %esi
    leaq 1(%r13), %rdx
    callq defeq
    testl %eax, %eax
    je eta_cert__false
    movl %ebp, %edi
    xorl %esi, %esi
    leaq 1(%r13), %rdx
    callq infer
    movl %eax, %ebx
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    xorl %edx, %edx
    callq inst1_m
    movl %ebx, %edi
    movl %eax, %esi
    leaq 1(%r13), %rdx
    callq defeq
    jmp eta_cert__out
eta_cert__false:
    xorl %eax, %eax
eta_cert__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size eta_cert, .-eta_cert
