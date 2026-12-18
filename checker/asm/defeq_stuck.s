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
    cmpl $6, %eax
    je defeq_stuck__lam_a
    cmpl $6, %ecx
    je defeq_stuck__lam_b
    cmpl $5, %eax
    je defeq_stuck__app_a
    cmpl $10, %eax
    je defeq_stuck__str_a
    cmpl $2, %eax
    je defeq_stuck__fvar
    cmpl $4, %eax
    je defeq_stuck__const
    jmp defeq_stuck__irrel
defeq_stuck__app_a:
    cmpl $5, %ecx
    je defeq_stuck__app_app
    cmpl $10, %ecx
    je defeq_stuck__app_str
    jmp defeq_stuck__irrel
defeq_stuck__str_a:
    cmpl $5, %ecx
    jne defeq_stuck__irrel
    movl 4(%r15,%rbp,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne defeq_stuck__irrel
    movl 8(%r15,%rax,4), %ecx
    cmpl 8260(%r14), %ecx
    jne defeq_stuck__irrel
    movl 12(%r15,%rax,4), %ecx
    cmpq $0, 8(%r15,%rcx,4)
    jne defeq_stuck__irrel
    movl $2, %edi
    callq lit_ok
    testl %eax, %eax
    je defeq_stuck__irrel
    movl 8(%r15,%rbx,4), %edi
    callq str_lit_to_ctor
    movl %eax, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq defeq
    jmp defeq_stuck__ret
defeq_stuck__app_str:
    movl 4(%r15,%rbx,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne defeq_stuck__irrel
    movl 8(%r15,%rax,4), %ecx
    cmpl 8260(%r14), %ecx
    jne defeq_stuck__irrel
    movl 12(%r15,%rax,4), %ecx
    cmpq $0, 8(%r15,%rcx,4)
    jne defeq_stuck__irrel
    movl $2, %edi
    callq lit_ok
    testl %eax, %eax
    je defeq_stuck__irrel
    movl 8(%r15,%rbp,4), %edi
    callq str_lit_to_ctor
    movl %ebx, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp defeq_stuck__ret
defeq_stuck__fvar:
    cmpl $2, %ecx
    jne defeq_stuck__irrel
    movl 8(%r15,%rbx,4), %eax
    cmpl 8(%r15,%rbp,4), %eax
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
defeq_stuck__app_app:
    movl %ebx, %edi
    callq spine_len
    movq %rax, %r13
    movl %edx, (%rsp)
    movl %ebp, %edi
    callq spine_len
    cmpq %rax, %r13
    jne defeq_stuck__irrel
    movl (%rsp), %edi
    movl %edx, %esi
    movq %r12, %rdx
    callq defeq
    testl %eax, %eax
    je defeq_stuck__irrel
    leaq 15(,%r13,8), %rcx
    andq $-16, %rcx
defeq_stuck__room:
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r13, %rdx
defeq_stuck__wm2f0l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne defeq_stuck__wm2f0l
    movl %ebp, %edi
    leaq (%rsp,%r13,4), %rsi
    movq %r13, %rdx
defeq_stuck__wm2f1l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne defeq_stuck__wm2f1l
    movq %rsp, %rdi
    leaq (%rsp,%r13,4), %rsi
    movq %r13, %rdx
    movq %r12, %rcx
    callq defeq_list
    leaq 15(,%r13,8), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
    testl %eax, %eax
    jne defeq_stuck__true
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
    jmp defeq_stuck__ret
defeq_stuck__true:
    movl $1, %eax
defeq_stuck__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size defeq_stuck, .-defeq_stuck
