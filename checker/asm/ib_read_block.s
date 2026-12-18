# @function ib_read_block

.text
.globl ib_read_block
.type ib_read_block, @function
ib_read_block:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rsi, 8(%rsp)
    movq 1112(%r14), %rax
    leaq (%rax,%rdi,8), %r12
    movq %r12, 0(%rsp)
    movq (%r12), %r13
    testw %r13w, %r13w
    je cl_reject
    movq %r13, %rax
    shrq $32, %rax
    testw %ax, %ax
    je cl_reject
    movl $72, %edi
    callq ib_alloc
    movq %rax, %rbx
    movzwl %r13w, %eax
    movl %eax, 0(%rbx)
    movq %r13, %rax
    shrq $32, %rax
    movzwl %ax, %eax
    movl %eax, 8(%rbx)
    movq 8(%rsp), %rax
    movl %eax, 12(%rbx)
    movl $0, 4(%rbx)
    movq %r12, 40(%rbx)
    movl 0(%rbx), %eax
    imulq $40, %rax, %rdi
    callq ib_alloc
    movq %rax, 48(%rbx)
    movq %r13, %rax
    shrq $16, %rax
    movzwl %ax, %eax
    imulq $24, %rax, %rdi
    callq ib_alloc
    movq %rax, 56(%rbx)
    movl 8(%rbx), %eax
    imulq $48, %rax, %rdi
    callq ib_alloc
    movq %rax, 64(%rbx)
    movl 0(%rbx), %eax
    leaq (,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 16(%rsp)
    movq 0(%rsp), %rsi
    addq $8, %rsi
    movq 48(%rbx), %rdi
    movq 16(%rsp), %r8
    movl 0(%rbx), %r9d
    xorl %ecx, %ecx
    movl $256, %r10d
    movq 1112(%r14), %r11
ib_read_block__ms:
    cmpq %r9, %rcx
    jae ib_read_block__ms_end
    movl 8(%rsi), %eax
    movl %eax, 0(%rdi)
    movl %eax, (%r8,%rcx,4)
    movl 16(%rsi), %eax
    movl %eax, 4(%rdi)
    movl %eax, 8(%rdi)
    movl 12(%rsi), %eax
    leaq (%r11,%rax,8), %rax
    movq %rax, 24(%rdi)
    movl 0(%rsi), %eax
    andl $16128, %eax
    movq %rax, 32(%rdi)
    andl %eax, %r10d
    addq $32, %rsi
    addq $40, %rdi
    addq $1, %rcx
    jmp ib_read_block__ms
ib_read_block__ms_end:
    movq %r10, 24(%rsp)
    movq 48(%rbx), %rax
    movq 24(%rax), %rax
    movq %rax, 32(%rbx)
    movq %r13, %rax
    shrq $16, %rax
    movzwl %ax, %eax
    movzwl %r13w, %ecx
    addq %rcx, %rax
    imulq $32, %rax, %rax
    movq 0(%rsp), %r12
    leaq 8(%r12,%rax), %r12
    movq 64(%rbx), %r13
    movl 8(%rbx), %ebp
ib_read_block__rs:
    testl %ebp, %ebp
    je ib_read_block__rs_end
    movl 8(%r12), %eax
    movl %eax, 0(%r13)
    movl 16(%r12), %ecx
    movl %ecx, 4(%r13)
    movl 24(%r12), %edx
    movl %edx, 8(%r13)
    movl 28(%r12), %eax
    movl %eax, 12(%r13)
    movl 20(%r12), %eax
    movl %eax, 20(%r13)
    movl 12(%r12), %eax
    movq 1112(%r14), %rsi
    leaq (%rsi,%rax,8), %rax
    movq %rax, 24(%r13)
    movq %r12, %rax
    addq $32, %rax
    movq %rax, 32(%r13)
    xorl %eax, %eax
    testl $256, 0(%r12)
    setne %al
    movq %rax, 40(%r13)
    movq 16(%rsp), %rdi
    movl 0(%rbx), %esi
    callq ib_rec_target
    movl %eax, 16(%r13)
    movl 20(%r13), %eax
    imulq $16, %rax, %rax
    addq %rax, %r12
    addq $32, %r12
    addq $48, %r13
    subl $1, %ebp
    jmp ib_read_block__rs
ib_read_block__rs_end:
    movq %rbx, %rdi
    callq ib_member_counts
    movq 48(%rbx), %r12
    movl 0(%rbx), %ebp
ib_read_block__tl:
    testl %ebp, %ebp
    je ib_read_block__tl_end
    movq 32(%rbx), %rdi
    movl (%rdi), %esi
    addq $4, %rdi
    movq 24(%r12), %rdx
    movl (%rdx), %ecx
    addq $4, %rdx
    callq lps_eq
    testl %eax, %eax
    je cl_reject
    addq $40, %r12
    subl $1, %ebp
    jmp ib_read_block__tl
ib_read_block__tl_end:
    movl 0(%rbx), %eax
    imulq $32, %rax, %rax
    movq 0(%rsp), %r12
    leaq 8(%r12,%rax), %r12
    movq %r12, %r13
    movq 0(%rsp), %rax
    movq (%rax), %rax
    shrq $16, %rax
    movzwl %ax, %ebp
ib_read_block__cp:
    testl %ebp, %ebp
    je ib_read_block__cp_end
    movl 24(%r12), %eax
    cmpq 8(%rsp), %rax
    jne cl_reject
    addq $32, %r12
    subl $1, %ebp
    jmp ib_read_block__cp
ib_read_block__cp_end:
    movq %r13, %r12
    movq 0(%rsp), %rax
    movq (%rax), %rax
    shrq $16, %rax
    movzwl %ax, %ebp
ib_read_block__cl:
    testl %ebp, %ebp
    je ib_read_block__cl_end
    movq 32(%rbx), %rdi
    movl (%rdi), %esi
    addq $4, %rdi
    movl 12(%r12), %eax
    movq 1112(%r14), %rdx
    leaq (%rdx,%rax,8), %rdx
    movl (%rdx), %ecx
    addq $4, %rdx
    callq lps_eq
    testl %eax, %eax
    je cl_reject
    addq $32, %r12
    subl $1, %ebp
    jmp ib_read_block__cl
ib_read_block__cl_end:
    movq 48(%rbx), %rax
    movl 12(%rax), %edi
    addq 8(%rsp), %rdi
    movl 4(%rax), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je ib_read_block__s0
    cmpb $3, 0(%r15,%rax,4)
    jne ib_read_block__s0
    movl 8(%r15,%rax,4), %eax
    movl %eax, 20(%rbx)
    jmp ib_read_block__z
ib_read_block__s0:
    callq st_mk_lzero
    movl %eax, 20(%rbx)
ib_read_block__z:
    callq st_mk_lzero
    movl %eax, %esi
    movl 20(%rbx), %edi
    callq lvl_equiv
    xorl %ecx, %ecx
    movl $2, %edx
    cmpl $1, %eax
    cmovel %edx, %ecx
    movq %rcx, 32(%rsp)
    movq 32(%rbx), %rdi
    callq ib_param_levels
    movl %eax, 28(%rbx)
    movq %rbx, %rdi
    movq 16(%rsp), %rsi
    callq ib_ctor_groups
    movq 64(%rbx), %rax
    movq 24(%rax), %r12
    movl (%r12), %esi
    testl %esi, %esi
    je ib_read_block__small
    subq $1, %rsi
    leaq 8(%r12), %rdi
    movq 32(%rbx), %rdx
    movl (%rdx), %ecx
    addq $4, %rdx
    callq lps_eq
    testl %eax, %eax
    je ib_read_block__small
    movq 32(%rbx), %rdi
    movl (%rdi), %esi
    addq $4, %rdi
    movl 4(%r12), %edx
    callq lps_has
    testl %eax, %eax
    jne ib_read_block__small
    movl 4(%r12), %eax
    movl %eax, 16(%rbx)
    orq $1, 32(%rsp)
    jmp ib_read_block__flags
ib_read_block__small:
    callq st_mk_nanon
    movl %eax, 16(%rbx)
ib_read_block__flags:
    movq 32(%rsp), %rax
    movl $4, %ecx
    orq %rax, %rcx
    cmpq $0, 24(%rsp)
    cmovneq %rcx, %rax
    movl %eax, 24(%rbx)
    movq %rbx, %rax
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_read_block, .-ib_read_block
