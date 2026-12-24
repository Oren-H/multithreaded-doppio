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
    movq 3768(%r14), %rax
    pushq %rax
    movl %edi, %ebx
    movq %rsi, %r12
    xorl %esi, %esi
    callq kr_x_get
    testl %eax, %eax
    jne whnf__ret
    cmpw $0, 2(%r15,%rbx,4)
    jne whnf__open
    movl %ebx, %edi
    movq %r12, %rsi
    xorl %edx, %edx
    callq wm_run
    testl %eax, %eax
    jne whnf__put
whnf__open:
    movl %ebx, %ebp
whnf__loop:
    subq $2, 64(%r14)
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
    jne whnf__r1
    movl 4(%r15,%rcx,4), %ecx
    cmpb $4, (%r15,%rcx,4)
    jne whnf__unfold
    movl 12(%r15,%rcx,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne whnf__unfold
    movl 8(%r15,%rcx,4), %edx
    movzbl 20(%r15,%rdx,4), %edx
    andl $31, %edx
    subl $8, %edx
    jbe whnf__unfold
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
    movl %eax, %edx
    movq 0(%rsp), %r11
    callq kr_x_put_w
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
whnf__r1:
    cmpb $4, (%r15,%rcx,4)
    jne whnf__unfold
    movl 12(%r15,%rcx,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne whnf__unfold
    movl 8(%r15,%rcx,4), %edx
    cmpl 8212(%r14), %edx
    je whnf__rn
    cmpl 8596(%r14), %edx
    jne whnf__unfold
    jmp whnf__rn
.size whnf, .-whnf
