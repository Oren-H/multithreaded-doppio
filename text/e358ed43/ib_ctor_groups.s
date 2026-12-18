# @function ib_ctor_groups

.text
.globl ib_ctor_groups
.type ib_ctor_groups, @function
ib_ctor_groups:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq %rsi, 0(%rsp)
    movq 40(%rbx), %rax
    movq (%rax), %rax
    shrq $16, %rax
    movzwl %ax, %eax
    movq %rax, 16(%rsp)
    leaq (,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 8(%rsp)
    movl 0(%rbx), %eax
    imulq $4, %rax, %rax
    movq 40(%rbx), %r12
    leaq 8(%r12,%rax,8), %r12
    xorl %r13d, %r13d
ib_ctor_groups__p1:
    cmpq 16(%rsp), %r13
    jae ib_ctor_groups__p2
    xorl %eax, %eax
    cmpl $1, 0(%rbx)
    je ib_ctor_groups__store
    movl 12(%rbx), %edi
    movl 28(%r12), %eax
    addq %rax, %rdi
    movl 16(%r12), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je ib_ctor_groups__none
ib_ctor_groups__head:
    cmpb $5, 0(%r15,%rax,4)
    jne ib_ctor_groups__headed
    movl 4(%r15,%rax,4), %eax
    jmp ib_ctor_groups__head
ib_ctor_groups__headed:
    cmpb $4, 0(%r15,%rax,4)
    jne ib_ctor_groups__none
    movl 12(%r15,%rax,4), %ecx
    cmpl 28(%rbx), %ecx
    jne ib_ctor_groups__none
    movl 8(%r15,%rax,4), %edx
    movq 0(%rsp), %rsi
    xorl %ecx, %ecx
ib_ctor_groups__find:
    cmpl 0(%rbx), %ecx
    jae ib_ctor_groups__none
    cmpl (%rsi,%rcx,4), %edx
    je ib_ctor_groups__hit
    addq $1, %rcx
    jmp ib_ctor_groups__find
ib_ctor_groups__hit:
    movl %ecx, %eax
    jmp ib_ctor_groups__store
ib_ctor_groups__none:
    movl 0(%rbx), %eax
ib_ctor_groups__store:
    movq 8(%rsp), %rcx
    movl %eax, (%rcx,%r13,4)
    addq $32, %r12
    addq $1, %r13
    jmp ib_ctor_groups__p1
ib_ctor_groups__p2:
    movq 56(%rbx), %r12
    xorl %r13d, %r13d
    xorl %ebp, %ebp
    movq 48(%rbx), %r11
ib_ctor_groups__m:
    cmpl 0(%rbx), %ebp
    jae ib_ctor_groups__done
    movl %r13d, 16(%r11)
    movl 0(%rbx), %eax
    imulq $4, %rax, %rax
    movq 40(%rbx), %r10
    leaq 8(%r10,%rax,8), %r10
    xorl %r9d, %r9d
    movq 8(%rsp), %r8
ib_ctor_groups__j:
    cmpq 16(%rsp), %r9
    jae ib_ctor_groups__mend
    cmpl (%r8,%r9,4), %ebp
    jne ib_ctor_groups__jnext
    movl 8(%r10), %eax
    movl %eax, 0(%r12)
    movl 16(%r10), %eax
    movl %eax, 4(%r12)
    movl 28(%r10), %eax
    movl %eax, 8(%r12)
    movl %ebp, 12(%r12)
    movl 12(%r10), %eax
    movq 1112(%r14), %rcx
    leaq (%rcx,%rax,8), %rcx
    movq %rcx, 16(%r12)
    addq $24, %r12
    addq $1, %r13
ib_ctor_groups__jnext:
    addq $32, %r10
    addq $1, %r9
    jmp ib_ctor_groups__j
ib_ctor_groups__mend:
    movl %r13d, %eax
    subl 16(%r11), %eax
    movl %eax, 20(%r11)
    addq $40, %r11
    addl $1, %ebp
    jmp ib_ctor_groups__m
ib_ctor_groups__done:
    movl %r13d, 4(%rbx)
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_ctor_groups, .-ib_ctor_groups
