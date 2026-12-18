# @function ib_nest_group_ctors ib_nest_frame_mates ib_nest_grow_group

.text
.globl ib_nest_group_ctors
.type ib_nest_group_ctors, @function
ib_nest_group_ctors:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, 0(%rsp)
    movq 0(%rsi), %rbp
    leaq 8(%rsi), %rbx
    movq $0, 8(%rsp)
    leaq (,%rbp,8), %rdi
    callq ib_alloc
    movq %rax, 16(%rsp)
    xorl %r12d, %r12d
ib_nest_group_ctors__scan:
    cmpq %rbp, %r12
    jae ib_nest_group_ctors__make
    movl 0(%rbx,%r12,8), %edi
    callq ib_nest_container
    cmpq $-1, %rax
    je cl_reject
    cmpq 0(%rsp), %rax
    je ib_nest_group_ctors__keep
    cmpq $0, 0(%rdx)
    jne cl_reject
ib_nest_group_ctors__keep:
    movq 16(%rsp), %rcx
    movq %rdx, (%rcx,%r12,8)
    movq 0(%rdx), %rax
    addq %rax, 8(%rsp)
    addq $1, %r12
    jmp ib_nest_group_ctors__scan
ib_nest_group_ctors__make:
    movq 8(%rsp), %rax
    leaq (%rax,%rax,2), %rdi
    shlq $3, %rdi
    addq $8, %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq 8(%rsp), %rcx
    movq %rcx, 0(%rax)
    leaq 8(%rax), %rdi
    xorl %r12d, %r12d
ib_nest_group_ctors__copy:
    cmpq %rbp, %r12
    jae ib_nest_group_ctors__done
    movq 16(%rsp), %rcx
    movq (%rcx,%r12,8), %rsi
    movq 0(%rsi), %r13
    leaq (%r13,%r13,2), %r13
    addq $8, %rsi
ib_nest_group_ctors__word:
    testq %r13, %r13
    je ib_nest_group_ctors__nextc
    movq (%rsi), %rax
    movq %rax, (%rdi)
    addq $8, %rsi
    addq $8, %rdi
    subq $1, %r13
    jmp ib_nest_group_ctors__word
ib_nest_group_ctors__nextc:
    addq $1, %r12
    jmp ib_nest_group_ctors__copy
ib_nest_group_ctors__done:
    movq 24(%rsp), %rax
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_group_ctors, .-ib_nest_group_ctors

.globl ib_nest_frame_mates
.type ib_nest_frame_mates, @function
ib_nest_frame_mates:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %edi
    movq %rdi, 0(%rsp)
    xorl %ebp, %ebp
    xorl %ebx, %ebx
    callq env_find
    testq %rax, %rax
    je ib_nest_frame_mates__alloc
    cmpb $4, 0(%rax)
    jne ib_nest_frame_mates__alloc
    movl 32(%rax), %ecx
    leaq (%rdx,%rcx,8), %rbx
    movl 0(%rbx), %ebp
    addq $4, %rbx
ib_nest_frame_mates__alloc:
    leaq (,%rbp,4), %rdi
    callq ib_alloc
    movq %rax, %r12
    xorl %r13d, %r13d
    xorl %ecx, %ecx
ib_nest_frame_mates__loop:
    cmpq %rbp, %rcx
    jae ib_nest_frame_mates__done
    movl (%rbx,%rcx,4), %eax
    cmpq 0(%rsp), %rax
    je ib_nest_frame_mates__next
    xorl %edx, %edx
ib_nest_frame_mates__seen:
    cmpq %r13, %rdx
    jae ib_nest_frame_mates__add
    cmpl (%r12,%rdx,4), %eax
    je ib_nest_frame_mates__next
    addq $1, %rdx
    jmp ib_nest_frame_mates__seen
ib_nest_frame_mates__add:
    movl %eax, (%r12,%r13,4)
    addq $1, %r13
ib_nest_frame_mates__next:
    addq $1, %rcx
    jmp ib_nest_frame_mates__loop
ib_nest_frame_mates__done:
    movq %r12, %rax
    movq %r13, %rdx
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_frame_mates, .-ib_nest_frame_mates

.globl ib_nest_grow_group
.type ib_nest_grow_group, @function
ib_nest_grow_group:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $72, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movq %rcx, 24(%rsp)
    movq %r8, 32(%rsp)
    movl %r9d, %ebx
    leaq 1(%r8), %rdi
    shlq $3, %rdi
    addq $8, %rdi
    callq ib_alloc
    movq %rax, 40(%rsp)
    leaq 8(%rax), %r13
    movq 16(%rsp), %rdx
    movl 0(%rdx), %ecx
    movl %ecx, 0(%r13)
    movl %ebx, 4(%r13)
    addq $8, %r13
    leaq 48(%rsp), %rsi
    movl 4(%rdx), %ecx
    movl %ecx, 4(%rsi)
    movq 8(%rdx), %rcx
    movq %rcx, 8(%rsi)
    movl 16(%rdx), %ecx
    movl %ecx, 16(%rsi)
    movl 20(%rdx), %ecx
    movl %ecx, 20(%rsi)
    xorl %r12d, %r12d
ib_nest_grow_group__loop:
    cmpq 32(%rsp), %r12
    jae ib_nest_grow_group__done
    movq 24(%rsp), %rcx
    movl (%rcx,%r12,4), %ebp
    leaq 48(%rsp), %rdx
    movl %ebp, 0(%rdx)
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    callq ib_nest_inst_type
    movl %ebp, 0(%r13,%r12,8)
    movl %edx, 4(%r13,%r12,8)
    addq $1, %r12
    jmp ib_nest_grow_group__loop
ib_nest_grow_group__done:
    movq 40(%rsp), %rax
    movq 32(%rsp), %rcx
    addq $1, %rcx
    movq %rcx, 0(%rax)
    addq $72, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_grow_group, .-ib_nest_grow_group
