# @function ib_class_majors

.text
.globl ib_class_majors
.type ib_class_majors, @function
ib_class_majors:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $56, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movl 12(%rdi), %eax
    movq %rax, 24(%rsp)
    movq %rcx, %rbx
    movq %r8, %r12
    movq %r9, %r13
ib_class_majors__key:
    testq %r12, %r12
    je ib_class_majors__ret
    movl 0(%rbx), %edi
    movl 4(%rbx), %esi
    callq st_mk_const
    movl %eax, %edi
    xorl %ebp, %ebp
ib_class_majors__app:
    movl 16(%rbx), %ecx
    cmpq %rcx, %rbp
    jae ib_class_majors__mty
    movq 8(%rbx), %rcx
    movl 0(%rcx,%rbp,4), %esi
    callq st_mk_app
    movl %eax, %edi
    addq $1, %rbp
    jmp ib_class_majors__app
ib_class_majors__mty:
    movl %edi, %r9d
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 16(%rsp), %rdx
    movq %rsi, %rcx
    movq %rdx, %r8
    callq ib_target_major_of
    xorl %ecx, %ecx
ib_class_majors__copy:
    cmpq $64, %rcx
    jae ib_class_majors__copied
    movq 0(%rax,%rcx), %rdx
    movq %rdx, 0(%r13,%rcx)
    addq $8, %rcx
    jmp ib_class_majors__copy
ib_class_majors__copied:
    movl 16(%r13), %eax
    cmpl $4294967295, %eax
    jne ib_class_majors__next
    xorl %ebp, %ebp
ib_class_majors__pin:
    movl 8(%r13), %ecx
    cmpq %rcx, %rbp
    jae ib_class_majors__fkc
    movq 24(%r13), %rcx
    movl 0(%rcx,%rbp,4), %edi
    xorl %esi, %esi
    movq 24(%rsp), %rdx
    callq infer
    addq $1, %rbp
    jmp ib_class_majors__pin
ib_class_majors__fkc:
    movl 0(%r13), %eax
    movl %eax, 32(%rsp)
    movq 24(%rsp), %rdi
    movl 4(%r13), %esi
    movq 24(%r13), %rdx
    movl 8(%r13), %ecx
    leaq 32(%rsp), %r8
    movl $1, %r9d
    callq ib_family_key_checks
ib_class_majors__next:
    addq $24, %rbx
    addq $64, %r13
    subq $1, %r12
    jmp ib_class_majors__key
ib_class_majors__ret:
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_majors, .-ib_class_majors
