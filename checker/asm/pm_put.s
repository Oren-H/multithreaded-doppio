# @function pm_put
.text
.globl pm_put
.type pm_put, @function
pm_put:
    testl $1024, 0(%r15,%rdi,4)
    jne pm_put__fresh
    testl $1024, 0(%r15,%rsi,4)
    jne pm_put__fresh
pm_put__write:
    xorl %r11d, %r11d
pm_put__store:
    movq %rsi, %r8
    shlq $32, %r8
    orq %rdi, %r8
    imulq $-1640531535, %r8, %rax
    shrq $27, %rax
    andq 592(%r14), %rax
    addq 896(%r14), %rax
    movzbl 1240(%r14), %ecx
    andl $1, %edx
    shll $8, %ecx
    orl %ecx, %edx
    orl %r11d, %edx
    movl 3860(%r14), %ecx
    cmpl %ecx, 28(%rax)
    je pm_put__over
    movq 0(%rax), %r9
    movq 8(%rax), %r10
    movq %r9, 16(%rax)
    movq %r10, 24(%rax)
    movq %r8, 0(%rax)
    movl %edx, 8(%rax)
    movl %ecx, 12(%rax)
    retq
pm_put__over:
    movq %rax, %r10
    jmp pm_over
pm_put__fresh:
    pushq %rdi
    pushq %rsi
    pushq %rdx
    testl $1024, 0(%r15,%rdi,4)
    je pm_put__fresh_b
    callq kr_fresh
    movq 16(%rsp), %rdi
    testl $1024, 0(%r15,%rdi,4)
    jne pm_put__skip
pm_put__fresh_b:
    movq 8(%rsp), %rdi
    testl $1024, 0(%r15,%rdi,4)
    je pm_put__fresh_ok
    callq kr_fresh
    movq 8(%rsp), %rdi
    testl $1024, 0(%r15,%rdi,4)
    jne pm_put__skip
pm_put__fresh_ok:
    popq %rdx
    popq %rsi
    popq %rdi
    jmp pm_put__write
pm_put__skip:
    popq %rdx
    popq %rsi
    popq %rdi
    cmpq $0, 536(%r14)
    je pm_put__ret
    movl $2, %r11d
    shll $8, %r11d
    jmp pm_put__store
pm_put__ret:
    retq
.size pm_put, .-pm_put
