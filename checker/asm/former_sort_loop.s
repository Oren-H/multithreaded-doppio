# @function former_sort_loop
.text
.globl former_sort_loop
.type former_sort_loop, @function
former_sort_loop:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %ebx
    movq %rsi, %rbp
    movq %rdx, %r12
former_sort_loop__loop:
    movl %ebx, %edi
    movq %r12, %rsi
    callq whnf
    movzbl 0(%r15,%rax,4), %ecx
    testq %rbp, %rbp
    jne former_sort_loop__pi
    cmpl $3, %ecx
    jne former_sort_loop__none
    movl 8(%r15,%rax,4), %eax
    jmp former_sort_loop__out
former_sort_loop__pi:
    cmpl $7, %ecx
    jne former_sort_loop__none
    movl 8(%r15,%rax,4), %ebx
    movl 4(%r15,%rax,4), %esi
    movq %r12, %rdi
    xorl %edx, %edx
    callq ctx_open
    movl %ebx, %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %ebx
    addq $1, %r12
    subq $1, %rbp
    jmp former_sort_loop__loop
former_sort_loop__none:
    xorl %eax, %eax
former_sort_loop__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size former_sort_loop, .-former_sort_loop
