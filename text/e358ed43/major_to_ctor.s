# @function major_to_ctor ctor_view

.text
.globl ctor_view
.type ctor_view, @function
ctor_view:
    pushq %rbx
    movl %edi, %ebx
    callq spine_len
    cmpb $4, 0(%r15,%rdx,4)
    jne ctor_view__stuck
    movl 8(%r15,%rdx,4), %edi
    callq env_find
    testq %rax, %rax
    je ctor_view__stuck
    cmpb $5, 0(%rax)
    jne ctor_view__stuck
    movq %rdx, %rcx
    movq %rax, %rdx
    movl %ebx, %eax
    popq %rbx
    retq
ctor_view__stuck:
    xorl %edx, %edx
    movl %ebx, %eax
    popq %rbx
    retq
.size ctor_view, .-ctor_view

.globl major_to_ctor
.type major_to_ctor, @function
major_to_ctor:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $136, %rsp
    movq %rsp, %rbp
    movq %rdi, 0(%rbp)
    movq %rsi, 8(%rbp)
    movq %rdx, 16(%rbp)
    movq %rcx, 24(%rbp)
    movl %edx, %edi
    callq ctor_view
    testq %rdx, %rdx
    jne major_to_ctor__ret
    movq 0(%rbp), %rax
    cmpl $1, 32(%rax)
    jne major_to_ctor__stuck
    movl 36(%rax), %ecx
    movq 8(%rbp), %rdx
    leaq (%rdx,%rcx,8), %rcx
    movl 0(%rcx), %edi
    movq %rdi, 80(%rbp)
    callq env_find
    testq %rax, %rax
    je major_to_ctor__stuck
    cmpb $5, 0(%rax)
    jne major_to_ctor__stuck
    movq %rax, 32(%rbp)
    movq %rdx, 40(%rbp)
    movl 24(%rax), %ecx
    movq %rcx, 96(%rbp)
    movl 20(%rax), %edi
    movq %rdi, 88(%rbp)
    callq env_find
    testq %rax, %rax
    je major_to_ctor__stuck
    cmpb $4, 0(%rax)
    jne major_to_ctor__stuck
    movq %rax, 48(%rbp)
    movq %rdx, 56(%rbp)
    movq $0, 72(%rbp)
    movq $0, 104(%rbp)
    movq 0(%rbp), %rax
    testl $256, 0(%rax)
    jne major_to_ctor__tmaj
    movq 88(%rbp), %rdi
    callq env_find_table
    movq %rax, 72(%rbp)
    testq %rax, %rax
    je major_to_ctor__and
    movq 48(%rbp), %rcx
    testl $65536, 0(%rcx)
    je major_to_ctor__and
    movl 0(%rax), %edx
    cmpq 80(%rbp), %rdx
    jne major_to_ctor__and
    cmpl 8292(%r14), %edx
    je major_to_ctor__and
    movq 32(%rbp), %rcx
    movl 12(%rcx), %ecx
    movq 40(%rbp), %rdx
    leaq (%rdx,%rcx,8), %rsi
    movq 48(%rbp), %rcx
    movl 12(%rcx), %ecx
    movq 56(%rbp), %rdx
    leaq (%rdx,%rcx,8), %rdi
    movl (%rsi), %ecx
    cmpl (%rdi), %ecx
    jne major_to_ctor__and
    xorl %edx, %edx
major_to_ctor__lps:
    cmpq %rcx, %rdx
    je major_to_ctor__eta_mode
    movl 4(%rsi,%rdx,4), %eax
    cmpl 4(%rdi,%rdx,4), %eax
    jne major_to_ctor__and
    addq $1, %rdx
    jmp major_to_ctor__lps
major_to_ctor__eta_mode:
    movq $1, 104(%rbp)
    jmp major_to_ctor__tmaj
major_to_ctor__and:
    movl 88(%rbp), %eax
    cmpl 8284(%r14), %eax
    jne major_to_ctor__stuck
    movq $2, 104(%rbp)
major_to_ctor__tmaj:
    movl 16(%rbp), %edi
    movl $1, %esi
    movq 24(%rbp), %rdx
    callq infer
    movl %eax, %edi
    movq 24(%rbp), %rsi
    callq whnf
    movl %eax, %eax
    movq %rax, 64(%rbp)
    movl %eax, %edi
    callq spine_len
    cmpb $4, 0(%r15,%rdx,4)
    jne major_to_ctor__stuck
    movl 8(%r15,%rdx,4), %ecx
    cmpq 88(%rbp), %rcx
    jne major_to_ctor__stuck
    movl 12(%r15,%rdx,4), %ecx
    movq %rcx, 112(%rbp)
    movq %rax, 120(%rbp)
    movl 8(%r15,%rcx,4), %r8d
    movq 104(%rbp), %rdx
    cmpq $1, %rdx
    je major_to_ctor__eta
    movq 32(%rbp), %rcx
    movl 12(%rcx), %ecx
    movq 40(%rbp), %rsi
    movl (%rsi,%rcx,8), %ecx
    cmpq %rcx, %r8
    jne major_to_ctor__stuck
    testq %rdx, %rdx
    jne major_to_ctor__and2
    cmpq 96(%rbp), %rax
    jb major_to_ctor__stuck
    xorl %ebx, %ebx
    jmp major_to_ctor__buf
major_to_ctor__and2:
    cmpq 96(%rbp), %rax
    jne major_to_ctor__stuck
    movq 72(%rbp), %rcx
    testq %rcx, %rcx
    je major_to_ctor__stuck
    cmpl $2, 4(%rcx)
    jne major_to_ctor__stuck
    movl 0(%rcx), %edx
    cmpq 80(%rbp), %rdx
    jne major_to_ctor__stuck
    movl 8(%rcx), %edx
    cmpq 96(%rbp), %rdx
    jne major_to_ctor__stuck
    movl $2, %ebx
    jmp major_to_ctor__buf
major_to_ctor__eta:
    movq 72(%rbp), %rcx
    movl 8(%rcx), %edx
    cmpq %rdx, %rax
    jne major_to_ctor__stuck
    movq 48(%rbp), %rcx
    movl 12(%rcx), %ecx
    movq 56(%rbp), %rsi
    movl (%rsi,%rcx,8), %ecx
    cmpq %rcx, %r8
    jne major_to_ctor__stuck
    movq 48(%rbp), %rdi
    movq 56(%rbp), %rsi
    movq 112(%rbp), %rdx
    callq family_never_zero
    testl %eax, %eax
    je major_to_ctor__stuck
    movq 72(%rbp), %rcx
    movl 4(%rcx), %ebx
major_to_ctor__buf:
    movq 120(%rbp), %rcx
    addq %rbx, %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
major_to_ctor__room:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, %r12
    movl 64(%rbp), %edi
    movq %r12, %rsi
    movq 120(%rbp), %rdx
    callq spine_fill
    xorl %r13d, %r13d
major_to_ctor__proj:
    cmpq %rbx, %r13
    je major_to_ctor__mk
    movl 88(%rbp), %edi
    movq %r13, %rsi
    movl 16(%rbp), %edx
    callq st_mk_proj
    movq 120(%rbp), %rcx
    addq %r13, %rcx
    movl %eax, (%r12,%rcx,4)
    addq $1, %r13
    jmp major_to_ctor__proj
major_to_ctor__mk:
    movl 80(%rbp), %edi
    movl 112(%rbp), %esi
    callq st_mk_const
    movl %eax, %edi
    movq %r12, %rsi
    xorl %edx, %edx
    movq 120(%rbp), %rcx
    addq %rbx, %rcx
    cmpq $0, 104(%rbp)
    jne major_to_ctor__app
    movq 96(%rbp), %rcx
major_to_ctor__app:
    callq mk_app_n
    movl %eax, %eax
    movq %rax, 128(%rbp)
    movq 24(%rbp), %rdi
    movl %eax, %esi
    callq wscoped
    testl %eax, %eax
    je major_to_ctor__stuck
    movl 128(%rbp), %edx
    movzwl 2(%r15,%rdx,4), %ecx
    testl %ecx, %ecx
    je major_to_ctor__closed
    cmpl $65535, %ecx
    jne major_to_ctor__stuck
    xorl %edi, %edi
    movl $4294967295, %esi
    callq has_loose_bvar_in
    testl %eax, %eax
    jne major_to_ctor__stuck
major_to_ctor__closed:
    movl 128(%rbp), %edi
    movl 16(%rbp), %esi
    callq leaf_guard
    testl %eax, %eax
    je major_to_ctor__stuck
    cmpq $1, 104(%rbp)
    je major_to_ctor__view
    movl 128(%rbp), %edi
    movl $1, %esi
    movq 24(%rbp), %rdx
    callq infer
    movl 64(%rbp), %edi
    movl %eax, %esi
    movq 24(%rbp), %rdx
    callq defeq
    testl %eax, %eax
    je major_to_ctor__stuck
    movl 128(%rbp), %edi
    movl 16(%rbp), %esi
    movq 24(%rbp), %rdx
    callq proof_irrel
    testl %eax, %eax
    je major_to_ctor__stuck
major_to_ctor__view:
    movl 128(%rbp), %edi
    callq ctor_view
    jmp major_to_ctor__ret
major_to_ctor__stuck:
    movl 16(%rbp), %eax
    xorl %edx, %edx
major_to_ctor__ret:
    movq %rbp, %rsp
    addq $136, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size major_to_ctor, .-major_to_ctor
