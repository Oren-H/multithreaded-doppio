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
    movabsq $11400714819323198485, %rax
    imulq %r8, %rax
    movzbl 600(%r14), %ecx
    shrq %cl, %rax
    andq $-32, %rax
    addq 896(%r14), %rax
    movzbl 1240(%r14), %ecx
    andl $1, %edx
    addl $1, %edx
    shll $8, %ecx
    orl %ecx, %edx
    orq %r11, %rdx
    movq 0(%rax), %r9
    movq 8(%rax), %r10
    movq %r9, 16(%rax)
    movq %r10, 24(%rax)
    movq %r8, 0(%rax)
    movq %rdx, 8(%rax)
    retq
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
    movl 528(%r14), %r11d
    shlq $24, %r11
    orq $2, %r11
    shlq $8, %r11
    jmp pm_put__store
pm_put__ret:
    retq
.size pm_put, .-pm_put
