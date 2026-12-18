# @function ib_check_block_classes

.text
.globl ib_check_block_classes
.type ib_check_block_classes, @function
ib_check_block_classes:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $104, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movl 12(%rdi), %eax
    movq %rax, 88(%rsp)
    leaq 48(%rsp), %rax
    movq $3, 0(%rax)
    movq %rsi, 8(%rax)
    movq %rdx, 16(%rax)
    movq $0, 24(%rax)
    movq $0, 32(%rax)
    movl $32, %edi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq 0(%rsp), %rdi
    movq %rax, %rsi
    callq ib_class_read
    testl %eax, %eax
    je cl_reject
    movq 24(%rsp), %rax
    movl 4(%rax), %edi
    imulq $24, %rdi, %rdi
    callq ib_alloc
    movq %rax, 32(%rsp)
    movq %rax, %r12
    movq 24(%rsp), %rax
    movq 8(%rax), %rbx
    movl 0(%rax), %ebp
ib_check_block_classes__slot:
    testq %rbp, %rbp
    je ib_check_block_classes__majors
    movl 0(%rbx), %eax
    cmpl $0, %eax
    jne ib_check_block_classes__slot_next
    movl 8(%rbx), %eax
    movl 12(%rbx), %ecx
    movl 4(%rbx), %edx
    movl %eax, 0(%r12)
    movl %ecx, 4(%r12)
    movl %edx, 16(%r12)
    movl $0, 20(%r12)
    movl %edx, %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 8(%r12)
    xorl %r13d, %r13d
ib_check_block_classes__canon:
    movl 16(%r12), %ecx
    cmpq %rcx, %r13
    jae ib_check_block_classes__closed0
    movq 16(%rbx), %rax
    movl 0(%rax,%r13,4), %esi
    leaq 48(%rsp), %rdi
    callq ib_replace_fvars
    movq 8(%r12), %rcx
    movl %eax, 0(%rcx,%r13,4)
    addq $1, %r13
    jmp ib_check_block_classes__canon
ib_check_block_classes__closed0:
    xorl %r13d, %r13d
ib_check_block_classes__closed:
    movl 16(%r12), %ecx
    cmpq %rcx, %r13
    jae ib_check_block_classes__key_next
    movq 8(%r12), %rax
    movl 0(%rax,%r13,4), %edx
    xorl %edi, %edi
    movl $4294967295, %esi
    callq has_loose_bvar_in
    testl %eax, %eax
    jne cl_reject
    movq 8(%r12), %rax
    movl 0(%rax,%r13,4), %edi
    callq ib_fvar_range
    cmpq 88(%rsp), %rax
    ja cl_reject
    addq $1, %r13
    jmp ib_check_block_classes__closed
ib_check_block_classes__key_next:
    addq $24, %r12
ib_check_block_classes__slot_next:
    addq $24, %rbx
    subq $1, %rbp
    jmp ib_check_block_classes__slot
ib_check_block_classes__majors:
    movq 24(%rsp), %rax
    movl 4(%rax), %edi
    shlq $6, %rdi
    callq ib_alloc
    movq %rax, 40(%rsp)
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 16(%rsp), %rdx
    movq 32(%rsp), %rcx
    movq 24(%rsp), %r8
    movl 4(%r8), %r8d
    movq %rax, %r9
    callq ib_class_majors
    movq 0(%rsp), %rax
    movl 0(%rax), %ebx
    xorl %ebp, %ebp
ib_check_block_classes__member:
    cmpq %rbx, %rbp
    jae ib_check_block_classes__ok
    movq 40(%rsp), %rcx
    movq 24(%rsp), %rax
    movl 4(%rax), %edx
    xorl %r8d, %r8d
ib_check_block_classes__count:
    testq %rdx, %rdx
    je ib_check_block_classes__counted
    movl 16(%rcx), %eax
    cmpq %rbp, %rax
    jne ib_check_block_classes__count_next
    addq $1, %r8
ib_check_block_classes__count_next:
    addq $64, %rcx
    subq $1, %rdx
    jmp ib_check_block_classes__count
ib_check_block_classes__counted:
    cmpq $1, %r8
    jne cl_reject
    addq $1, %rbp
    jmp ib_check_block_classes__member
ib_check_block_classes__ok:
    movq 24(%rsp), %rax
    movq 40(%rsp), %rdx
    movq %rdx, 24(%rax)
    addq $104, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_block_classes, .-ib_check_block_classes
