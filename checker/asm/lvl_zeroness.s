# @function lvl_zeroness
.text
.globl lvl_zeroness
.type lvl_zeroness, @function
lvl_zeroness:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl %edi, %edi
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $17, %eax
    je lvl_zeroness__r0
    cmpl $18, %eax
    jne lvl_zeroness__full
    movl 8(%r15,%rdi,4), %ecx
    movzbl 0(%r15,%rcx,4), %eax
    cmpl $17, %eax
    jne lvl_zeroness__full
    leaq -32(%rsp), %rcx
    cmpq 56(%r14), %rcx
    jb cl_exhausted
lvl_zeroness__r0:
    xorl %eax, %eax
    retq
lvl_zeroness__full:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl $1, %ebp
lvl_zeroness__loop:
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $18, %eax
    je lvl_zeroness__max
    cmpl $19, %eax
    je lvl_zeroness__imax
    cmpl $17, %eax
    je lvl_zeroness__never
    cmpl $16, %eax
    je lvl_zeroness__zero
    cmpl $20, %eax
    jne cl_exhausted
    movl $2, %eax
    jmp lvl_zeroness__out
lvl_zeroness__zero:
    movl %ebp, %eax
    jmp lvl_zeroness__out
lvl_zeroness__never:
    xorl %eax, %eax
    jmp lvl_zeroness__out
lvl_zeroness__imax:
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zeroness__loop
lvl_zeroness__max:
    movl 8(%r15,%rbx,4), %edi
    callq lvl_zeroness
    testl %eax, %eax
    je lvl_zeroness__out
    cmpl %eax, %ebp
    cmovbl %eax, %ebp
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zeroness__loop
lvl_zeroness__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size lvl_zeroness, .-lvl_zeroness
