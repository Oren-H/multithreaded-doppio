# @function ib_classes_nfs

.text
.globl ib_classes_nfs
.type ib_classes_nfs, @function
ib_classes_nfs:
    pushq %rbx
    pushq %rbp
    pushq %r12
    subq $48, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movq %rcx, 24(%rsp)
    movl 4(%r8), %ebp
    movq 24(%r8), %rbx
    movq %rbp, %rdi
    shlq $6, %rdi
    callq ib_alloc
    movq %rax, 32(%rsp)
    movq %rax, %r12
ib_classes_nfs__class:
    testq %rbp, %rbp
    je ib_classes_nfs__ret
    xorl %ecx, %ecx
ib_classes_nfs__copy:
    cmpq $64, %rcx
    jae ib_classes_nfs__copied
    movq 0(%rbx,%rcx), %rdx
    movq %rdx, 0(%r12,%rcx)
    addq $8, %rcx
    jmp ib_classes_nfs__copy
ib_classes_nfs__copied:
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq %rbx, %rdx
    movq 16(%rsp), %rcx
    movq 24(%rsp), %r8
    callq ib_target_major_nfs
    movq %rax, 40(%r12)
    movl %edx, 60(%r12)
    addq $64, %rbx
    addq $64, %r12
    subq $1, %rbp
    jmp ib_classes_nfs__class
ib_classes_nfs__ret:
    movq 32(%rsp), %rax
    addq $48, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_classes_nfs, .-ib_classes_nfs
