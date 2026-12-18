# @function ib_class_prefix_binders

.text
.globl ib_class_prefix_binders
.type ib_class_prefix_binders, @function
ib_class_prefix_binders:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movl 0(%rbx), %edi
    movq 32(%rbx), %rax
    movl 0(%rax), %eax
    addq %rax, %rdi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, %r12
    movq 8(%rbx), %r8
    xorl %ecx, %ecx
ib_class_prefix_binders__par:
    movl 0(%rbx), %eax
    cmpq %rax, %rcx
    je ib_class_prefix_binders__pard
    movl 0(%r8,%rcx,4), %edx
    movzbl 0(%r15,%rdx,4), %esi
    cmpl $2, %esi
    jne ib_class_prefix_binders__park
    movl 12(%r15,%rdx,4), %edx
ib_class_prefix_binders__park:
    movl %edx, 0(%r12,%rcx,4)
    addq $1, %rcx
    jmp ib_class_prefix_binders__par
ib_class_prefix_binders__pard:
    xorl %ebp, %ebp
    xorl %r13d, %r13d
ib_class_prefix_binders__loop:
    movq 32(%rbx), %rax
    movl 0(%rax), %ecx
    cmpq %rcx, %rbp
    je ib_class_prefix_binders__some
    imulq $24, %rbp, %r9
    addq 8(%rax), %r9
    movl 0(%rbx), %edx
    addq %rbp, %rdx
    cmpl $0, 0(%r9)
    jne ib_class_prefix_binders__minor
    movq %rbx, %rdi
    movq %r13, %rsi
    callq ib_gen_motive_ty
    addq $1, %r13
    jmp ib_class_prefix_binders__ty
ib_class_prefix_binders__minor:
    movl 12(%r9), %esi
    movl 4(%rbx), %eax
    cmpq %rax, %rsi
    jae ib_class_prefix_binders__none
    movq 40(%rbx), %rax
    movq 0(%rax,%rsi,8), %rax
    movq 0(%rax), %r10
    leaq 8(%rax), %r8
    movl 8(%r9), %r11d
    xorl %ecx, %ecx
ib_class_prefix_binders__find:
    cmpq %r10, %rcx
    je ib_class_prefix_binders__none
    cmpl %r11d, 0(%r8)
    je ib_class_prefix_binders__found
    addq $24, %r8
    addq $1, %rcx
    jmp ib_class_prefix_binders__find
ib_class_prefix_binders__found:
    movq %rdx, %rcx
    movq %r8, %rdx
    movq %rbx, %rdi
    callq ib_class_minor_ty
ib_class_prefix_binders__ty:
    testl %eax, %eax
    je ib_class_prefix_binders__none
    movl 0(%rbx), %ecx
    addq %rbp, %rcx
    movl %eax, 0(%r12,%rcx,4)
    addq $1, %rbp
    jmp ib_class_prefix_binders__loop
ib_class_prefix_binders__some:
    movl $1, %eax
    movq %r12, %rdx
    jmp ib_class_prefix_binders__ret
ib_class_prefix_binders__none:
    xorl %eax, %eax
    xorl %edx, %edx
ib_class_prefix_binders__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_prefix_binders, .-ib_class_prefix_binders
