# @function whnf
.text
.globl whnf
.type whnf, @function
whnf:
    subq $1, 64(%r14)
    jb cl_exhausted
    movzbl (%r15,%rdi,4), %eax
    cmpl $3, %eax
    je whnf__easy
    cmpl $4, %eax
    jb whnf__tests
    cmpl $6, %eax
    jbe whnf__full
whnf__tests:
    cmpl $7, %eax
    je whnf__easy
    cmpl $3, %eax
    je whnf__easy
    cmpl $2, %eax
    je whnf__easy
    cmpl $9, %eax
    je whnf__easy
    cmpl $10, %eax
    je whnf__easy
whnf__full:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movq %rsi, %r12
    movl $0, %esi
    callq kr_x_get
    testl %eax, %eax
    jne whnf__ret
    movl %ebx, %ebp
whnf__loop:
    subq $1, 64(%r14)
    jb cl_exhausted
    movl %ebp, %edi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
whnf__wc:
    movl %eax, %r13d
    cmpb $5, (%r15,%r13,4)
    jne whnf__unfold
    movl 4(%r15,%r13,4), %ecx
    cmpb $5, (%r15,%rcx,4)
    jne whnf__rn
    movl 4(%r15,%rcx,4), %ecx
    cmpb $4, (%r15,%rcx,4)
    jne whnf__unfold
whnf__rn:
    movl %r13d, %edi
    movq %r12, %rsi
    callq reduce_nat
    testq %rax, %rax
    je whnf__unfold
    movzbl (%r15,%rax,4), %ecx
    cmpl $9, %ecx
    je whnf__put
    cmpl $10, %ecx
    je whnf__put
    movl %eax, %ebp
    jmp whnf__loop
whnf__unfold:
    movl %r13d, %edi
    movq %r12, %rdx
    callq whnf_core_ua
    testq %rax, %rax
    jne whnf__wc
whnf__e1:
    movl %r13d, %eax
whnf__put:
    movl %eax, %r13d
    movl %ebx, %edi
    movl $0, %esi
    movl %eax, %edx
    callq kr_x_put
    movl %r13d, %eax
whnf__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
whnf__easy:
    movl %edi, %eax
    retq
.size whnf, .-whnf
