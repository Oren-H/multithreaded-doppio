# @function names_consts names_consts_go names_consts_child
.text
.globl names_consts
.type names_consts, @function
names_consts:
    movl %esi, %esi
    movl 0(%r15,%rsi,4), %eax
    andl $1536, %eax
    cmpl $1536, %eax
    jne names_consts__no
    cmpq $0, 536(%r14)
    jne names_consts__no
    pushq %rbx
    pushq %r12
    pushq %r13
    movq %rdi, %r12
    leaq 276824064(%r14), %rbx
    movq %rsi, %rdi
    leaq -8(%rsp), %r13
    callq names_consts_child
    testq %rax, %rax
    jle names_consts__zero
    movq %r12, %rdi
    movq %rax, %rsi
    callq lpu_subset
names_consts__out:
    popq %r13
    popq %r12
    popq %rbx
    retq
names_consts__zero:
    xorl %eax, %eax
    jmp names_consts__out
names_consts__no:
    xorl %eax, %eax
    retq
.size names_consts, .-names_consts
.globl names_consts_go
.type names_consts_go, @function
names_consts_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $5, %eax
    jne names_consts_go__other
names_consts_go__two:
    pushq %rdi
    movl 4(%r15,%rdi,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je names_consts_go__a_none
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne names_consts_go__a_walk
    testl $1024, 0(%r15,%rdi,4)
    jne names_consts_go__a_res
names_consts_go__a_kept:
    movq 4194312(%rbx,%rcx,8), %rax
names_consts_go__b:
    movq (%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je names_consts_go__b_none
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne names_consts_go__b_walk
    testl $1024, 0(%r15,%rdi,4)
    jne names_consts_go__b_res
names_consts_go__b_kept:
    orq 4194312(%rbx,%rcx,8), %rax
names_consts_go__put:
    popq %rdi
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    movq %rdi, 4194304(%rbx,%rcx,8)
    movq %rax, 4194312(%rbx,%rcx,8)
    andb $-5, 1(%r15,%rdi,4)
    retq
    retq
    retq
names_consts_go__a_walk:
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_go__a_lpu
    callq names_consts_go
    jmp names_consts_go__b
names_consts_go__a_lpu:
    callq lpu_go_m
    jmp names_consts_go__b
names_consts_go__b_walk:
    pushq %rax
    subq $8, %rsp
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_go__b_lpu
    callq names_consts_go
names_consts_go__b_or:
    addq $8, %rsp
    popq %rcx
    orq %rcx, %rax
    jmp names_consts_go__put
names_consts_go__b_lpu:
    callq lpu_go_m
    jmp names_consts_go__b_or
names_consts_go__a_none:
    xorl %eax, %eax
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_go__b
    movq %r13, %rdx
    movl $1, %eax
    callq res_walk_set
    xorl %eax, %eax
    jmp names_consts_go__b
names_consts_go__a_res:
    movq %r13, %rdx
    movl $1, %eax
    callq res_walk_set
    movq (%rsp), %rdi
    movl 4(%r15,%rdi,4), %ecx
    andl $0x1ffffe, %ecx
    jmp names_consts_go__a_kept
names_consts_go__b_none:
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_go__put
    pushq %rax
    subq $8, %rsp
    movq %r13, %rdx
    movl $1, %eax
    callq res_walk_set
    addq $8, %rsp
    popq %rax
    jmp names_consts_go__put
names_consts_go__b_res:
    pushq %rax
    subq $8, %rsp
    movq %r13, %rdx
    movl $1, %eax
    callq res_walk_set
    addq $8, %rsp
    popq %rax
    movq (%rsp), %rdi
    movl 8(%r15,%rdi,4), %ecx
    andl $0x1ffffe, %ecx
    jmp names_consts_go__b_kept
names_consts_go__other:
    cmpl $6, %eax
    je names_consts_go__two
    cmpl $7, %eax
    je names_consts_go__two
    cmpl $4, %eax
    je names_consts_go__const
    cmpl $3, %eax
    je names_consts_go__sort
    cmpl $11, %eax
    je names_consts_go__proj
    cmpl $8, %eax
    je names_consts_go__let
    cmpl $2, %eax
    jne cl_exhausted
    pushq %rdi
    jmp names_consts_go__one
names_consts_go__const:
    movl 8(%r15,%rdi,4), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je names_consts_go__missing
    pushq %rdi
    movl 12(%r15,%rdi,4), %edi
    callq lpu_go
    jmp names_consts_go__put
names_consts_go__sort:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    callq lpu_go
    jmp names_consts_go__put
names_consts_go__proj:
    movl 8(%r15,%rdi,4), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je names_consts_go__missing
    pushq %rdi
names_consts_go__one:
    movl 12(%r15,%rdi,4), %edi
    callq names_consts_child
    jmp names_consts_go__put
names_consts_go__let:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    callq names_consts_child
    pushq %rax
    subq $8, %rsp
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq names_consts_child
    orq %rax, 8(%rsp)
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq names_consts_child
    addq $8, %rsp
    popq %rcx
    orq %rcx, %rax
    jmp names_consts_go__put
names_consts_go__missing:
    movq %r13, %rsp
    xorl %eax, %eax
    retq
.size names_consts_go, .-names_consts_go
.globl names_consts_child
.type names_consts_child, @function
names_consts_child:
    testl $512, 0(%r15,%rdi,4)
    je names_consts_child__none
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne names_consts_child__walk
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_child__kept
    pushq %rcx
    movq %r13, %rdx
    movl $1, %eax
    callq res_walk_set
    popq %rcx
names_consts_child__kept:
    movq 4194312(%rbx,%rcx,8), %rax
    retq
names_consts_child__walk:
    testl $1024, 0(%r15,%rdi,4)
    jne names_consts_go
    jmp lpu_go_m
names_consts_child__none:
    testl $1024, 0(%r15,%rdi,4)
    je names_consts_child__zero
    movq %r13, %rdx
    movl $1, %eax
    subq $8, %rsp
    callq res_walk_set
    addq $8, %rsp
names_consts_child__zero:
    xorl %eax, %eax
    retq
.size names_consts_child, .-names_consts_child
