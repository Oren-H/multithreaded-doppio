# @function pm_way pm_far pm_in pm_over
.text
.globl pm_way
.type pm_way, @function
pm_way:
    pushq %rdi
    pushq %rsi
    movq 3864(%r14), %rsi
    xorl %edi, %edi
    movl %r8d, %eax
    movq %r8, %r11
    shrq $32, %r11
    leaq (%rax,%r11,4), %rax
    shlq $2, %rax
    andq $268435440, %rax
    movl $8, %r11d
    jmp pm_way__look
pm_way__home:
    leaq (%r8,%rdi), %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %r11
    shrq $32, %r11
    xorq %r11, %rax
    movabsq $11400714819323198485, %r11
    imulq %r11, %rax
    shrq $36, %rax
    andq $-16, %rax
    movl $8, %r11d
pm_way__look:
    cmpl %r9d, 12(%rsi,%rax)
    jne pm_way__ret
    cmpq %r8, (%rsi,%rax)
    jne pm_way__next
    cmpb %cl, 9(%rsi,%rax)
    je pm_way__ret
pm_way__next:
    addq $16, %rax
    andq $268435440, %rax
    subl $1, %r11d
    jne pm_way__look
    addl $1, %edi
    cmpl $66, %edi
    jb pm_way__home
    movl $-1, %r11d
    jmp pm_way__look
pm_way__ret:
    addq %rsi, %rax
    popq %rsi
    popq %rdi
    retq
.size pm_way, .-pm_way
.globl pm_far
.type pm_far, @function
pm_far:
    pushq %rax
    movl 3860(%r14), %r9d
    callq pm_way
    xorl %ecx, %ecx
    cmpl %r9d, 12(%rax)
    jne pm_far__ret
    movzbl 8(%rax), %ecx
    addl $1, %ecx
pm_far__ret:
    popq %rax
    retq
.size pm_far, .-pm_far
.globl pm_in
.type pm_in, @function
pm_in:
    movl 3860(%r14), %r9d
    movl %edx, %ecx
    shrl $8, %ecx
    subq $8, %rsp
    callq pm_way
    addq $8, %rsp
    cmpl %r9d, 12(%rax)
    je pm_in__set
    subl $1, 3856(%r14)
pm_in__set:
    movq %r8, (%rax)
    movl %edx, 8(%rax)
    movl %r9d, 12(%rax)
    retq
.size pm_in, .-pm_in
.globl pm_over
.type pm_over, @function
pm_over:
    cmpl $2, 3856(%r14)
    jb pm_over__tight
    pushq %rax
    pushq %r8
    pushq %rdx
    movq 16(%r10), %r8
    cmpq $-1, %r8
    je pm_over__new
    movl 24(%r10), %edx
    movq $-1, 16(%r10)
    callq pm_in
pm_over__new:
    popq %rdx
    popq %r8
    callq pm_in
    movl %r9d, 28(%r10)
    popq %rax
    retq
pm_over__tight:
    cmpq $-1, 16(%r10)
    jne pm_over__shift
    movl $0, 28(%r10)
    jmp pm_over__first
pm_over__shift:
    movq 0(%r10), %r9
    movq %r9, 16(%r10)
    movq 8(%r10), %r9
    movq %r9, 24(%r10)
pm_over__first:
    movl 3860(%r14), %r9d
    movq %r8, 0(%r10)
    movl %edx, 8(%r10)
    movl %r9d, 12(%r10)
    retq
.size pm_over, .-pm_over
