# @function iota_case_at
.text
.globl iota_case_at
.type iota_case_at, @function
iota_case_at:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testq %rdi, %rdi
    jne iota_case_at__k
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdx, %rbx
    movq %rcx, %rbp
    movq %r8, %r12
    movl %esi, %edi
    callq env_find
    testq %rax, %rax
    je iota_case_at__true
    cmpb $4, 0(%rax)
    jne iota_case_at__true
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    cmpq %rbp, %rcx
    jne iota_case_at__true
    movq %rax, %rdi
    movq %rdx, %rsi
    movq %rbx, %rdx
    movq %rbp, %rcx
    movq %r12, %r8
    callq former_never_zero
    xorl $1, %eax
    jmp iota_case_at__out
iota_case_at__true:
    movl $1, %eax
iota_case_at__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
iota_case_at__k:
    xorl %eax, %eax
    retq
.size iota_case_at, .-iota_case_at
