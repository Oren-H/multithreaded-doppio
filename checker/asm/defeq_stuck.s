# @function defeq_stuck
.text
.globl defeq_stuck
.type defeq_stuck, @function
defeq_stuck:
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
    movzbl 0(%r15,%rbx,4), %eax
    movzbl 0(%r15,%rbp,4), %ecx
    cmpl $5, %eax
    je defeq_stuck__app_a
    cmpl $6, %eax
    je defeq_stuck__lam_a
    cmpl $6, %ecx
    je defeq_stuck__lam_b
    cmpl $2, %eax
    je defeq_stuck__fvar
    cmpl $4, %eax
    je defeq_stuck__const
    jmp defeq_stuck__irrel
defeq_stuck__app_a:
    cmpl $5, %ecx
    je defeq_stuck__app_app
    cmpl $6, %ecx
    je defeq_stuck__lam_b
    jmp defeq_stuck__irrel
defeq_stuck__fvar:
    cmpl $2, %ecx
    jne defeq_stuck__irrel
    movl 8(%r15,%rbx,4), %eax
    cmpq $536870912, %rax
    jae defeq_stuck__named
    cmpl 8(%r15,%rbp,4), %eax
    je defeq_stuck__true
    jmp defeq_stuck__irrel
defeq_stuck__named:
    cmpl %ebp, %ebx
    je defeq_stuck__true
    jmp defeq_stuck__irrel
defeq_stuck__const:
    cmpl $4, %ecx
    jne defeq_stuck__irrel
    movl 8(%r15,%rbx,4), %eax
    cmpl 8(%r15,%rbp,4), %eax
    jne defeq_stuck__irrel
    movl 12(%r15,%rbx,4), %edi
    movl 12(%r15,%rbp,4), %esi
    callq lvl_equiv_list
    cmpl $2, %eax
    je cl_decline
    testl %eax, %eax
    jne defeq_stuck__true
    jmp defeq_stuck__irrel
defeq_stuck__aa_sl_one:
    addq $1, %r13
    jmp defeq_stuck__aa_k
defeq_stuck__ab_sl_one:
    addq $1, %rax
    jmp defeq_stuck__ab_k
defeq_stuck__app_app:
    xorl %r13d, %r13d
defeq_stuck__aa_sl:
    movl 4(%r15,%rdi,4), %edi
    cmpb $5, (%r15,%rdi,4)
    jne defeq_stuck__aa_sl_one
    movl 4(%r15,%rdi,4), %edi
    addq $2, %r13
    cmpb $5, (%r15,%rdi,4)
    je defeq_stuck__aa_sl
defeq_stuck__aa_k:
    xorl %eax, %eax
defeq_stuck__ab_sl:
    movl 4(%r15,%rsi,4), %esi
    cmpb $5, (%r15,%rsi,4)
    jne defeq_stuck__ab_sl_one
    movl 4(%r15,%rsi,4), %esi
    addq $2, %rax
    cmpb $5, (%r15,%rsi,4)
    je defeq_stuck__ab_sl
defeq_stuck__ab_k:
    cmpq %rax, %r13
    jne defeq_stuck__irrel
    callq defeq
    testl %eax, %eax
    je defeq_stuck__irrel
    movl %ebx, (%rsp)
    movl %ebp, 4(%rsp)
    leaq 15(,%r13,8), %rcx
    andq $-16, %rcx
defeq_stuck__room:
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %r13, %rdx
defeq_stuck__wm2f0l:
    movl 8(%r15,%rbx,4), %eax
    movl 4(%r15,%rbx,4), %ebx
    movl %eax, -4(%rsp,%rdx,4)
    subq $1, %rdx
    jne defeq_stuck__wm2f0l
    leaq (%rsp,%r13,4), %rbx
    movq %r13, %rdx
defeq_stuck__wm2f1l:
    movl 8(%r15,%rbp,4), %eax
    movl 4(%r15,%rbp,4), %ebp
    movl %eax, -4(%rbx,%rdx,4)
    subq $1, %rdx
    jne defeq_stuck__wm2f1l
    leaq (%rbx,%r13,4), %rbp
    negq %r13
defeq_stuck__dl_loop:
    movl (%rbx,%r13,4), %edi
    cmpl (%rbp,%r13,4), %edi
    jne defeq_stuck__dl_call
    subq $1, 64(%r14)
    jb cl_exhausted
defeq_stuck__dl_next:
    addq $1, %r13
    jne defeq_stuck__dl_loop
    movq %rbp, %rcx
    subq %rbx, %rcx
    leaq 15(,%rcx,2), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
    movl (%rsp), %ebx
    movl 4(%rsp), %ebp
    jmp defeq_stuck__true
defeq_stuck__dl_call:
    movl (%rbp,%r13,4), %esi
    movq %r12, %rdx
    cmpq $-1, %r13
    je defeq_stuck__open
    callq defeq
    testl %eax, %eax
    jne defeq_stuck__dl_next
    movq %rbp, %rcx
    subq %rbx, %rcx
    leaq 15(,%rcx,2), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
    movl (%rsp), %ebx
    movl 4(%rsp), %ebp
    jmp defeq_stuck__irrel
defeq_stuck__lam_a:
    movl 4(%r15,%rbx,4), %edi
    movl 8(%r15,%rbx,4), %esi
    movl %ebp, %edx
    movq %r12, %rcx
    callq eta_cert
    testl %eax, %eax
    jne defeq_stuck__true
    jmp defeq_stuck__irrel
defeq_stuck__lam_b:
    movl 4(%r15,%rbp,4), %edi
    movl 8(%r15,%rbp,4), %esi
    movl %ebx, %edx
    movq %r12, %rcx
    callq eta_cert
    testl %eax, %eax
    jne defeq_stuck__true
defeq_stuck__irrel:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq stuck_irrel
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_stuck__open:
    movq %rbp, %rcx
    subq %rbx, %rcx
    leaq 15(,%rcx,2), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
    movq (%rsp), %r8
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp dq_last
defeq_stuck__true:
    movl $1, %eax
defeq_stuck__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
.size defeq_stuck, .-defeq_stuck
