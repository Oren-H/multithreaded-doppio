# @function unit_like_loop unit_like_struct
.text
.globl unit_like_loop
.type unit_like_loop, @function
unit_like_loop:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movq %rsi, %rbp
    movq %rbx, 0(%rsp)
    movq %rbx, %rdi
    movq %rbx, %rsi
    cmpl $0, 68(%r14)
    je cl_exhausted
    callq pm_get
    testl %eax, %eax
    jne unit_like_loop__kept
unit_like_loop__loop:
    subq $1, 64(%r14)
    jb cl_exhausted
    movl %ebx, %edi
    movq %rbp, %rsi
    callq whnf
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne unit_like_loop__struct
    movl 8(%r15,%rax,4), %ebx
    movl 4(%r15,%rax,4), %esi
    movq %rbp, %rdi
    xorl %edx, %edx
    callq ctx_open
    movl %ebx, %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %ebx
    addq $1, %rbp
    jmp unit_like_loop__loop
unit_like_loop__struct:
    movl %eax, %edi
    movq %rbp, %rsi
    callq unit_like_struct
    movl %eax, %ebx
    movq 0(%rsp), %rdi
    movq %rdi, %rsi
    movl %eax, %edx
    callq pm_put
    movl %ebx, %eax
    jmp unit_like_loop__out
unit_like_loop__kept:
    subl $1, %eax
unit_like_loop__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size unit_like_loop, .-unit_like_loop
.globl unit_like_struct
.type unit_like_struct, @function
unit_like_struct:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movq %rsi, %rbp
    callq spine_len
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $4, %ecx
    jne unit_like_struct__false
    movq %rax, %r12
    movl 12(%r15,%rdx,4), %r13d
    movl 8(%r15,%rdx,4), %edi
    callq env_find_table
    testq %rax, %rax
    je unit_like_struct__false
    testl $65536, 0(%rdx)
    je unit_like_struct__false
    movl 12(%rdx), %esi
    movl (%rcx,%rsi,8), %esi
    cmpq 8(%r15,%r13,4), %rsi
    jne unit_like_struct__false
    movl 8(%rax), %esi
    cmpq %rsi, %r12
    jne unit_like_struct__false
    movl 4(%rax), %ecx
    movq %rcx, 0(%rsp)
    movl 0(%rax), %edi
    callq env_find
    testq %rax, %rax
    je unit_like_struct__false
    cmpb $5, 0(%rax)
    jne unit_like_struct__false
    movl 16(%rax), %ecx
    movl %edi, %r11d
    movl 12(%rax), %edi
    leaq (%rdx,%rdi,8), %rdi
    movl (%rdi), %r8d
    addq $4, %rdi
    leaq 16(%r15,%r13,4), %rsi
    movq 8(%r15,%r13,4), %rdx
    cmpq %r8, %rdx
    jbe unit_like_struct__nok
    movq %r8, %rdx
unit_like_struct__nok:
    callq inst_lparams_x
    movq %r12, %rcx
unit_like_struct__peel:
    testq %rcx, %rcx
    je unit_like_struct__peeled
    movzbl 0(%r15,%rax,4), %edx
    cmpl $7, %edx
    jne unit_like_struct__false
    movl 8(%r15,%rax,4), %eax
    subq $1, %rcx
    jmp unit_like_struct__peel
unit_like_struct__peeled:
    movl %eax, %r13d
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
    callq spine_fill
    movl %r13d, %edi
    leaq (%rsp,%r12,4), %rsi
    movq %r12, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_m
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    addq %rcx, %rsp
    movl %eax, %ebx
    movq 0(%rsp), %r12
unit_like_struct__fields:
    testq %r12, %r12
    je unit_like_struct__true
    movzbl 0(%r15,%rbx,4), %ecx
    cmpl $7, %ecx
    jne unit_like_struct__false
    movl 4(%r15,%rbx,4), %r13d
    movl %r13d, %edi
    movq %rbp, %rsi
    callq is_prop_type
    testl %eax, %eax
    jne unit_like_struct__open
    movl %r13d, %edi
    movq %rbp, %rsi
    callq unit_like_loop
    testl %eax, %eax
    je unit_like_struct__false
unit_like_struct__open:
    movq %rbp, %rdi
    movl %r13d, %esi
    xorl %edx, %edx
    callq ctx_open
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %ebx
    addq $1, %rbp
    subq $1, %r12
    jmp unit_like_struct__fields
unit_like_struct__true:
    movl $1, %eax
    jmp unit_like_struct__out
unit_like_struct__false:
    xorl %eax, %eax
unit_like_struct__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size unit_like_struct, .-unit_like_struct
