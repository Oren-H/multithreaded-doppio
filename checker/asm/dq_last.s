# @function dq_last
.text
.globl dq_last
.type dq_last, @function
dq_last:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $24, %rsp
    movq %r8, 8(%rsp)
    movq %rdx, 16(%rsp)
    cmpl $-1, 3744(%r14)
    jne dq_last__call
    testl $1024, 0(%r15,%rdi,4)
    jne dq_last__call
    testl $1024, 0(%r15,%rsi,4)
    jne dq_last__call
    subq $1, 64(%r14)
    jbe cl_exhausted
    movq %rsi, %r8
    shlq $32, %r8
    orq %rdi, %r8
    imulq $-1640531535, %r8, %rax
    shrq $27, %rax
    andq 592(%r14), %rax
    addq 896(%r14), %rax
    movzbl 1240(%r14), %ecx
    cmpq %r8, 0(%rax)
    jne dq_last__way1
    cmpb %cl, 9(%rax)
    jne dq_last__way1
    movzbl 8(%rax), %eax
    jmp dq_last__got
dq_last__way1:
    cmpq %r8, 16(%rax)
    jne dq_last__mark
    cmpb %cl, 25(%rax)
    jne dq_last__body
    movzbl 24(%rax), %eax
    jmp dq_last__got
dq_last__mark:
    cmpq $-1, 16(%rax)
    jne dq_last__body
    callq pm_far
    testl %ecx, %ecx
    je dq_last__body
    leal -1(%rcx), %eax
    jmp dq_last__got
dq_last__body:
    movq %r8, (%rsp)
    callq defeq_body
    movq (%rsp), %r8
    imulq $-1640531535, %r8, %r10
    shrq $27, %r10
    andq 592(%r14), %r10
    addq 896(%r14), %r10
    movzbl 1240(%r14), %ecx
    shll $8, %ecx
    leal (%rax,%rcx), %edx
    movl 3860(%r14), %ecx
    cmpl %ecx, 28(%r10)
    je dq_last__over
    movq 0(%r10), %r9
    movq 8(%r10), %r11
    movq %r9, 16(%r10)
    movq %r11, 24(%r10)
    movq %r8, 0(%r10)
    movl %edx, 8(%r10)
    movl %ecx, 12(%r10)
dq_last__got:
    testl %eax, %eax
    jne dq_last__yes
    movl 8(%rsp), %edi
    movl 12(%rsp), %esi
    movq 16(%rsp), %rdx
    addq $24, %rsp
    jmp stuck_irrel
dq_last__yes:
    addq $24, %rsp
    retq
dq_last__over:
    callq pm_over
    jmp dq_last__got
dq_last__call:
    callq defeq
    jmp dq_last__got
.size dq_last, .-dq_last
