# @function reduce_proj

.text
.globl reduce_proj
.type reduce_proj, @function
reduce_proj:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %r12
    pushq %r13
    movl %edi, %ebx
    movq %rsi, %r12
    movl %edx, %edi
    movq %rcx, %rsi
    callq proj_lit_to_ctor
    movl %eax, %r13d
    movl %ebx, %edi
    movq %r12, %rsi
    callq env_find_proj
    testq %rax, %rax
    je reduce_proj__none
    movq %rax, %rbx
    movl 12(%rdx), %eax
    movl (%rcx,%rax,8), %r8d
    movl %r13d, %edx
    xorl %eax, %eax
reduce_proj__walk:
    cmpb $5, 0(%r15,%rdx,4)
    jne reduce_proj__head
    movl 4(%r15,%rdx,4), %edx
    addq $1, %rax
    jmp reduce_proj__walk
reduce_proj__head:
    cmpb $4, 0(%r15,%rdx,4)
    jne reduce_proj__none
    movl 8(%r15,%rdx,4), %ecx
    cmpl 0(%rbx), %ecx
    jne reduce_proj__none
    movl 4(%rbx), %esi
    movl 8(%rbx), %edi
    addq %rdi, %rsi
    cmpq %rsi, %rax
    jne reduce_proj__none
    movl 12(%r15,%rdx,4), %esi
    movq 8(%r15,%rsi,4), %rsi
    cmpq %r8, %rsi
    jne reduce_proj__none
    movl 4(%rbx), %esi
    subq %r12, %rsi
    subq $1, %rsi
    movl %r13d, %edx
reduce_proj__step:
    testq %rsi, %rsi
    je reduce_proj__take
    movl 4(%r15,%rdx,4), %edx
    subq $1, %rsi
    jmp reduce_proj__step
reduce_proj__take:
    movl 8(%r15,%rdx,4), %r12d
    movq %rax, %r13
    movl %ecx, %edi
    callq env_find
    testq %rax, %rax
    je reduce_proj__none
    cmpb $5, 0(%rax)
    jne reduce_proj__none
    movl 16(%rax), %edx
reduce_proj__peel:
    testq %r13, %r13
    je reduce_proj__ok
    cmpb $7, 0(%r15,%rdx,4)
    jne reduce_proj__none
    movl 8(%r15,%rdx,4), %edx
    subq $1, %r13
    jmp reduce_proj__peel
reduce_proj__ok:
    movl %r12d, %eax
    popq %r13
    popq %r12
    popq %rbx
    retq
reduce_proj__none:
    xorl %eax, %eax
    popq %r13
    popq %r12
    popq %rbx
    retq
.size reduce_proj, .-reduce_proj
