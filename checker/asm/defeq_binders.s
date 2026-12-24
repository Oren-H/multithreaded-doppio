# @function defeq_binders
.text
.globl defeq_binders
.type defeq_binders, @function
defeq_binders:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $56, %rsp
    movq %rsp, %rbp
    movq %rdx, 0(%rbp)
    movzbl 0(%r15,%rdi,4), %r8d
    movq %r8, 8(%rbp)
    movq %rdi, 16(%rbp)
    movq %rsi, 24(%rbp)
    movl $1, %r12d
    movq %rdi, %rax
    movq %rsi, %rcx
defeq_binders__count:
    movl 8(%r15,%rax,4), %r9d
    movl 8(%r15,%rcx,4), %r10d
    movzbl 0(%r15,%r9,4), %r11d
    cmpl %r8d, %r11d
    jne defeq_binders__counted
    movzbl 0(%r15,%r10,4), %r11d
    cmpl %r8d, %r11d
    jne defeq_binders__counted
    movq %r9, %rax
    movq %r10, %rcx
    addq $1, %r12
    jmp defeq_binders__count
defeq_binders__counted:
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
defeq_binders__room:
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, %rbx
    xorl %r13d, %r13d
    movl 4(%r15,%rsi,4), %eax
    movq %rax, 32(%rbp)
    movl 4(%r15,%rdi,4), %ecx
    cmpl %eax, %ecx
    je defeq_binders__mkfv
    movq %rcx, %rdi
defeq_binders__dom_cmp:
    movq 32(%rbp), %rsi
    movq 0(%rbp), %rdx
    addq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je defeq_binders__false
defeq_binders__mkfv:
    movq 0(%rbp), %rdi
    addq %r13, %rdi
    movq 32(%rbp), %rsi
    xorl %edx, %edx
    callq ctx_open
    movl %eax, (%rbx,%r13,4)
    subq $1, 64(%r14)
    jb cl_exhausted
    leaq 1(%r13), %rax
    cmpq %r12, %rax
    je defeq_binders__inner
    movq 16(%rbp), %rcx
    movl 8(%r15,%rcx,4), %ecx
    movq %rcx, 16(%rbp)
    movq 24(%rbp), %rcx
    movl 8(%r15,%rcx,4), %ecx
    movq %rcx, 24(%rbp)
    movq %rax, %r13
defeq_binders__inst_dom2:
    movq 24(%rbp), %rax
    movl 4(%r15,%rax,4), %edi
    leaq (%rbx,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movq %rax, 32(%rbp)
    movq 16(%rbp), %rcx
    movl 4(%r15,%rcx,4), %edi
    movq 24(%rbp), %rcx
    cmpl 4(%r15,%rcx,4), %edi
    je defeq_binders__mkfv
    leaq (%rbx,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movq %rax, %rdi
    jmp defeq_binders__dom_cmp
defeq_binders__inner:
    movq %rax, %r13
    movq 16(%rbp), %rax
    movl 8(%r15,%rax,4), %edi
    leaq (%rbx,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movq %rax, 32(%rbp)
    movq 24(%rbp), %rax
    movl 8(%r15,%rax,4), %edi
    leaq (%rbx,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movq %rax, 40(%rbp)
    movq %rax, %rsi
    movq 32(%rbp), %rdi
    movq 0(%rbp), %rdx
    addq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je defeq_binders__false
    cmpq $6, 8(%rbp)
    jne defeq_binders__true
    movq 32(%rbp), %rdi
    xorl %esi, %esi
    movq 0(%rbp), %rdx
    addq %r13, %rdx
    callq infer
    movq %rax, 32(%rbp)
    movq 40(%rbp), %rdi
    xorl %esi, %esi
    movq 0(%rbp), %rdx
    addq %r13, %rdx
    callq infer
    movq %rax, %rsi
    movq 32(%rbp), %rdi
    movq 0(%rbp), %rdx
    addq %r13, %rdx
    callq defeq
    movq %rbp, %rsp
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_binders__true:
    movl $1, %eax
    movq %rbp, %rsp
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_binders__false:
    xorl %eax, %eax
defeq_binders__out:
    movq %rbp, %rsp
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size defeq_binders, .-defeq_binders
