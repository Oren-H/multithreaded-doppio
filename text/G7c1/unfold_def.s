# @function unfold_def
.text
.globl unfold_def
.type unfold_def, @function
unfold_def:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    callq spine_len
    cmpb $4, (%r15,%rdx,8)
    jne unfold_def__none
    movq %rax, %r12
    movl %edx, %ebp
    movl 8(%r15,%rdx,8), %edi
    callq env_find
    testq %rax, %rax
    je unfold_def__none
    cmpb $2, 0(%rax)
    jne unfold_def__none
    movl 12(%r15,%rbp,8), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,8)
    jne unfold_def__none
    movl %ebp, %edi
    callq const_val_at
    testq %r12, %r12
    je unfold_def__ret
    movl %eax, %ebp
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
unfold_def__buf:
    subq %rcx, %rsp
    movq %rcx, %r13
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
    callq spine_fill
    movl %ebp, %edi
    movq %rsp, %rsi
    xorl %edx, %edx
    movq %r12, %rcx
    callq mk_app_n
    addq %r13, %rsp
    jmp unfold_def__ret
unfold_def__none:
    xorl %eax, %eax
unfold_def__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size unfold_def, .-unfold_def
