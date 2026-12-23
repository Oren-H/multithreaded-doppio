# @function wm_iota
.text
.globl wm_iota
.type wm_iota, @function
wm_iota:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %r12d
    movl %ecx, %r13d
    movq %r8, 0(%rsp)
    movl 16(%rbx), %eax
    movl 24(%rbx), %ecx
    addq $1, %rcx
wm_iota__peel:
    cmpb $7, (%r15,%rax,4)
    jne wm_iota__none
    movl 8(%r15,%rax,4), %eax
    subq $1, %rcx
    jne wm_iota__peel
    movl %r13d, %edx
    xorl %eax, %eax
wm_iota__w:
    cmpb $5, (%r15,%rdx,4)
    jne wm_iota__wh
    movl 4(%r15,%rdx,4), %edx
    addq $1, %rax
    jmp wm_iota__w
wm_iota__wh:
    cmpb $4, (%r15,%rdx,4)
    jne wm_iota__prep
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %ecx
    testl %ecx, %ecx
    je wm_iota__prep
    movq 1248(%r14), %r8
    leaq (%r8,%rcx,8), %r9
    cmpb $5, (%r9)
    jne wm_iota__prep
    cmpl 8212(%r14), %edi
    jne wm_iota__have
    cmpq $1, %rax
    jne wm_iota__have
wm_iota__prep:
    movq %rbx, %rdi
    movq %rbp, %rsi
    movl %r13d, %edx
    movq 0(%rsp), %rcx
    callq prepare_major
    testq %rdx, %rdx
    je wm_iota__none
    movl %eax, %r13d
    movq %rdx, %r9
    movq %rcx, %r8
    movl %eax, %edx
    xorl %eax, %eax
wm_iota__v:
    cmpb $5, (%r15,%rdx,4)
    jne wm_iota__vh
    movl 4(%r15,%rdx,4), %edx
    addq $1, %rax
    jmp wm_iota__v
wm_iota__vh:
    movl 8(%r15,%rdx,4), %edi
wm_iota__have:
    movl 32(%rbx), %ecx
    movl 36(%rbx), %esi
    leaq (%rbp,%rsi,8), %rsi
wm_iota__rule:
    testl %ecx, %ecx
    je wm_iota__none
    cmpl 0(%rsi), %edi
    je wm_iota__found
    addq $16, %rsi
    subl $1, %ecx
    jmp wm_iota__rule
wm_iota__found:
    movl 4(%rsi), %ecx
    movq %rcx, 8(%rsp)
    movl 24(%r9), %edx
    addq %rcx, %rdx
    cmpq %rax, %rdx
    jne wm_iota__none
    testl $256, 0(%rbx)
    jne wm_iota__ok
    movl 12(%rsi), %eax
    testl %eax, %eax
    jne wm_iota__fire
    movl 12(%r9), %eax
    movl (%r8,%rax,8), %edx
    jmp wm_iota__nocert
wm_iota__fire:
    movl 4(%rbp,%rax,8), %edx
wm_iota__nocert:
    movl 20(%r9), %eax
    movl 16(%r15,%rax,4), %eax
    testl %eax, %eax
    je wm_iota__ask
    movq 1248(%r14), %r8
    leaq (%r8,%rax,8), %rax
    cmpb $4, (%rax)
    jne wm_iota__ask
    testl $131072, 0(%rax)
    je wm_iota__ask
    movl 12(%rax), %ecx
    cmpl (%r8,%rcx,8), %edx
    jne wm_iota__ask
wm_iota__ok:
    movl %edi, %esi
    movl 8(%rbx), %edi
    movl %r12d, %edx
    callq rule_body_at
    movl %r13d, %edx
    movq 8(%rsp), %rcx
    jmp wm_iota__ret
wm_iota__ask:
    xorl %eax, %eax
    movl $1, %edx
    jmp wm_iota__ret
wm_iota__none:
    xorl %eax, %eax
    xorl %edx, %edx
wm_iota__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size wm_iota, .-wm_iota
