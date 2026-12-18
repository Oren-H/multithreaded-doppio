# @function ib_class_minor_slot

.text
.globl ib_class_minor_slot
.type ib_class_minor_slot, @function
ib_class_minor_slot:
    movl 0(%rdi), %ecx
    movq 8(%rdi), %r8
    xorl %r9d, %r9d
    xorl %eax, %eax
    xorl %r10d, %r10d
ib_class_minor_slot__loop:
    testq %rcx, %rcx
    je ib_class_minor_slot__done
    cmpl $1, 0(%r8)
    jne ib_class_minor_slot__next
    cmpl %esi, 12(%r8)
    jne ib_class_minor_slot__next
    cmpl %edx, 8(%r8)
    jne ib_class_minor_slot__next
    testq %r9, %r9
    jne ib_class_minor_slot__count
    movq 16(%r8), %rax
    movl 4(%r8), %r10d
ib_class_minor_slot__count:
    addq $1, %r9
ib_class_minor_slot__next:
    addq $24, %r8
    subq $1, %rcx
    jmp ib_class_minor_slot__loop
ib_class_minor_slot__done:
    cmpq $1, %r9
    jne cl_reject
    movq %r10, %rdx
    retq
.size ib_class_minor_slot, .-ib_class_minor_slot
