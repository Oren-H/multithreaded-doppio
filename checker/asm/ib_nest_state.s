# @function ib_key_in ib_nest_ds_closed ib_nest_walk_stack ib_nest_accept_group ib_nest_ctor_nf ib_nest_tbl

.text
.globl ib_key_in
.type ib_key_in, @function
ib_key_in:
    movl 0(%rsi), %r8d
    movl 4(%rsi), %r9d
    movl 16(%rsi), %r10d
ib_key_in__cell:
    testq %rdi, %rdi
    je ib_key_in__no
    leaq 8(%rdi), %rax
    cmpl %r8d, 0(%rax)
    jne ib_key_in__next
    cmpl %r9d, 4(%rax)
    jne ib_key_in__next
    cmpl %r10d, 16(%rax)
    jne ib_key_in__next
    movq 8(%rax), %rax
    movq 8(%rsi), %rdx
    xorl %ecx, %ecx
ib_key_in__ds:
    cmpq %r10, %rcx
    jae ib_key_in__yes
    movl (%rdx,%rcx,4), %r11d
    cmpl %r11d, (%rax,%rcx,4)
    jne ib_key_in__next
    addq $1, %rcx
    jmp ib_key_in__ds
ib_key_in__next:
    movq 0(%rdi), %rdi
    jmp ib_key_in__cell
ib_key_in__yes:
    movl $1, %eax
    retq
ib_key_in__no:
    xorl %eax, %eax
    retq
.size ib_key_in, .-ib_key_in
.globl ib_nest_ds_closed
.type ib_nest_ds_closed, @function
ib_nest_ds_closed:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl 4(%rdi), %ebx
    movl 0(%rdi), %eax
    addq %rax, %rbx
    movq 8(%rsi), %rbp
    movl 16(%rsi), %r13d
    xorl %r12d, %r12d
ib_nest_ds_closed__loop:
    cmpq %r13, %r12
    jae ib_nest_ds_closed__yes
    movl (%rbp,%r12,4), %edi
    callq ib_fvar_range
    cmpq %rbx, %rax
    ja ib_nest_ds_closed__no
    addq $1, %r12
    jmp ib_nest_ds_closed__loop
ib_nest_ds_closed__yes:
    movl $1, %eax
    jmp ib_nest_ds_closed__ret
ib_nest_ds_closed__no:
    xorl %eax, %eax
ib_nest_ds_closed__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_ds_closed, .-ib_nest_ds_closed
.globl ib_nest_walk_stack
.type ib_nest_walk_stack, @function
ib_nest_walk_stack:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %rsi
    callq ib_nest_ds_closed
    testl %eax, %eax
    movq %rbp, %rax
    je ib_nest_walk_stack__ret
    leaq 80(%rbx), %rax
ib_nest_walk_stack__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_nest_walk_stack, .-ib_nest_walk_stack
.globl ib_nest_accept_group
.type ib_nest_accept_group, @function
ib_nest_accept_group:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, %rbx
    movq %rsp, %rbp
    movl 4(%rsi), %eax
    movl %eax, 4(%rbp)
    movq 8(%rsi), %rax
    movq %rax, 8(%rbp)
    movl 16(%rsi), %eax
    movl %eax, 16(%rbp)
    movl 20(%rsi), %eax
    movl %eax, 20(%rbp)
    movq 0(%rdx), %r12
    leaq 8(%rdx), %r13
ib_nest_accept_group__loop:
    testq %r12, %r12
    je ib_nest_accept_group__ret
    movl 0(%r13), %eax
    movl %eax, 0(%rbp)
    movq 88(%rbx), %rdi
    movq %rbp, %rsi
    callq ib_key_in
    testl %eax, %eax
    jne ib_nest_accept_group__next
    movl $32, %edi
    callq ib_alloc
    movq 88(%rbx), %rcx
    movq %rcx, 0(%rax)
    leaq 8(%rax), %rcx
    movl 0(%rbp), %edx
    movl %edx, 0(%rcx)
    movl 4(%rbp), %edx
    movl %edx, 4(%rcx)
    movq 8(%rbp), %rdx
    movq %rdx, 8(%rcx)
    movl 16(%rbp), %edx
    movl %edx, 16(%rcx)
    movl 20(%rbp), %edx
    movl %edx, 20(%rcx)
    movq %rax, 88(%rbx)
ib_nest_accept_group__next:
    addq $8, %r13
    subq $1, %r12
    jmp ib_nest_accept_group__loop
ib_nest_accept_group__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_accept_group, .-ib_nest_accept_group
.globl ib_nest_ctor_nf
.type ib_nest_ctor_nf, @function
ib_nest_ctor_nf:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $56, %rsp
    movq %rdi, %rbx
    movl %esi, %r13d
    movl %edx, %edx
    movq %rdx, 48(%rsp)
    movq $0, 0(%rsp)
    movq 0(%rbx), %rax
    movq %rax, 8(%rsp)
    movq 8(%rbx), %rax
    movq %rax, 16(%rsp)
    movq 0(%rax), %rax
    movq %rax, 24(%rsp)
    movq 40(%rbx), %rdi
    leaq 40(,%rdi,4), %rdi
    callq ib_alloc
    movq %rax, %rbp
    movl %r13d, 8(%rbp)
    movq 24(%rbx), %rax
    movl %eax, 12(%rbp)
    leaq 40(%rbp), %rax
    movq %rax, 16(%rbp)
    movq 40(%rbx), %rax
    movq %rax, 24(%rbp)
    xorl %r12d, %r12d
ib_nest_ctor_nf__ds:
    cmpq 40(%rbx), %r12
    jae ib_nest_ctor_nf__ty
    movq 32(%rbx), %rax
    movl (%rax,%r12,4), %esi
    movq %rsp, %rdi
    callq ib_replace_fvars
    movq 16(%rbp), %rcx
    movl %eax, (%rcx,%r12,4)
    addq $1, %r12
    jmp ib_nest_ctor_nf__ds
ib_nest_ctor_nf__ty:
    movq %rsp, %rdi
    movq 48(%rsp), %rsi
    callq ib_replace_fvars
    movl %eax, %eax
    movq %rax, 32(%rbp)
    movq 0(%rbx), %rcx
    movq 104(%rcx), %rax
    movq %rax, 0(%rbp)
    movq %rbp, 104(%rcx)
    addq $1, 112(%rcx)
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_ctor_nf, .-ib_nest_ctor_nf
.globl ib_nest_tbl
.type ib_nest_tbl, @function
ib_nest_tbl:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    movq %rdi, %rbx
    movq 112(%rbx), %rdi
    shlq $3, %rdi
    callq ib_alloc
    movq 112(%rbx), %rcx
    movq 104(%rbx), %rdx
ib_nest_tbl__loop:
    testq %rcx, %rcx
    je ib_nest_tbl__ret
    subq $1, %rcx
    movq %rdx, (%rax,%rcx,8)
    movq 0(%rdx), %rdx
    jmp ib_nest_tbl__loop
ib_nest_tbl__ret:
    movq 112(%rbx), %rdx
    popq %rbx
    retq
.size ib_nest_tbl, .-ib_nest_tbl
