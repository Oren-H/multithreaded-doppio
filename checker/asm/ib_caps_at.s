# @function ib_caps_at

.text
.globl ib_caps_at
.type ib_caps_at, @function
ib_caps_at:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl %edx, %r12d
    movq %rcx, %r13
    movq $4, 0(%r13)
    movl 12(%rbx), %eax
    movq %rax, 24(%r13)
    movl 0(%rbx), %eax
    cmpq %rax, %rbp
    jae ib_caps_at__all
    imulq $40, %rbp, %rcx
    addq 48(%rbx), %rcx
    movl 12(%rcx), %eax
    shlq $32, %rax
    movl 12(%rbx), %edx
    orq %rdx, %rax
    movq %rax, 24(%r13)
    movl 8(%rcx), %edi
    callq ib_former_shape
    testl %edx, %edx
    jne ib_caps_at__all
    movq 0(%r13), %rax
    orq $131072, %rax
    movq %rax, 0(%r13)
ib_caps_at__all:
    movl 0(%rbx), %edi
    addq $2, %rdi
    shrq %rdi
    shlq $3, %rdi
    callq ib_alloc
    movl 0(%rbx), %ecx
    leaq 2(%rcx), %rdx
    shrq %rdx
    shlq $3, %rdx
    movq $0, -8(%rax,%rdx)
    movl %ecx, (%rax)
    movq 48(%rbx), %rsi
    xorl %edx, %edx
    testq %rcx, %rcx
    je ib_caps_at__alld
ib_caps_at__allp:
    movl 0(%rsi), %edi
    movl %edi, 4(%rax,%rdx,4)
    addq $40, %rsi
    incq %rdx
    cmpq %rcx, %rdx
    jne ib_caps_at__allp
ib_caps_at__alld:
    movq %rax, 32(%r13)
    xorl %edi, %edi
    movl 0(%rbx), %eax
    cmpq %rax, %rbp
    jae ib_caps_at__csz
    imulq $40, %rbp, %rcx
    addq 48(%rbx), %rcx
    movl 20(%rcx), %edi
ib_caps_at__csz:
    movq %rdi, (%rsp)
    addq $2, %rdi
    shrq %rdi
    shlq $3, %rdi
    callq ib_alloc
    movq (%rsp), %rcx
    leaq 2(%rcx), %rdx
    shrq %rdx
    shlq $3, %rdx
    movq $0, -8(%rax,%rdx)
    movl %ecx, (%rax)
    testq %rcx, %rcx
    je ib_caps_at__ctd
    imulq $40, %rbp, %rsi
    addq 48(%rbx), %rsi
    movl 16(%rsi), %esi
    imulq $24, %rsi, %rsi
    addq 56(%rbx), %rsi
    xorl %edx, %edx
ib_caps_at__ctp:
    movl 0(%rsi), %edi
    movl %edi, 4(%rax,%rdx,4)
    addq $24, %rsi
    incq %rdx
    cmpq %rcx, %rdx
    jne ib_caps_at__ctp
ib_caps_at__ctd:
    movq %rax, 40(%r13)
    movq $0, 48(%r13)
    movq $0, 56(%r13)
    cmpq $1, (%rsp)
    jne ib_caps_at__done
    testl %r12d, %r12d
    jne ib_caps_at__done
    imulq $40, %rbp, %rcx
    addq 48(%rbx), %rcx
    cmpl $0, 12(%rcx)
    jne ib_caps_at__done
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq ib_flags_at
    testl $4096, %eax
    je ib_caps_at__done
    movq 0(%r13), %rax
    orq $65536, %rax
    movq %rax, 0(%r13)
ib_caps_at__done:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_caps_at, .-ib_caps_at
