# @function prepare_major

.text
.globl prepare_major
.type prepare_major, @function
prepare_major:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rdi, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rcx, 16(%rsp)
    testl $256, 0(%rdi)
    jne prepare_major__m2c
    movl %edx, %eax
    xorl %ebx, %ebx
    cmpb $10, 0(%r15,%rdx,4)
    je prepare_major__notctor
    callq major_to_ctor
    movq %rax, %rbx
    movq %rdx, %rbp
    movq %rcx, %r12
    testq %rdx, %rdx
    je prepare_major__proof
    cmpb $5, 0(%r15,%rax,4)
    jne prepare_major__out
    movl 4(%r15,%rax,4), %ecx
    cmpb $4, 0(%r15,%rcx,4)
    jne prepare_major__out
    movl 12(%r15,%rcx,4), %edx
    cmpl $0, 8(%r15,%rdx,4)
    jne prepare_major__out
    movl 8(%r15,%rcx,4), %edx
    cmpl 8212(%r14), %edx
    jne prepare_major__out
    jmp prepare_major__proof
prepare_major__notctor:
    movq %rax, %rbx
    xorl %ebp, %ebp
    xorl %r12d, %r12d
prepare_major__proof:
    movl %ebx, %edi
    movq 0(%rsp), %rsi
    movq 8(%rsp), %rdx
    movq 16(%rsp), %rcx
    callq major_is_proof
    testl %eax, %eax
    jne prepare_major__out
    movl %ebx, %edi
    movq 16(%rsp), %rsi
    callq whnf
    movl %eax, %edi
    movq 16(%rsp), %rsi
    callq lit_major_to_ctor
    movl %eax, %edx
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 16(%rsp), %rcx
prepare_major__m2c:
    callq major_to_ctor
    jmp prepare_major__ret
prepare_major__out:
    movq %rbx, %rax
    movq %rbp, %rdx
    movq %r12, %rcx
prepare_major__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size prepare_major, .-prepare_major
