# @function reduce_proj proj_lazy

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
    movl %edx, %r13d
    cmpb $10, 0(%r15,%rdx,4)
    jne reduce_proj__nolit
    movl %edx, %edi
    movq %rcx, %rsi
    callq proj_lit_to_ctor
    movl %eax, %r13d
reduce_proj__nolit:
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
    cmpb $5, 0(%r15,%rdx,4)
    jne reduce_proj__head
reduce_proj__walk:
    movl 4(%r15,%rdx,4), %edx
    addq $1, %rax
    cmpb $5, 0(%r15,%rdx,4)
    je reduce_proj__walk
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
    testq %rsi, %rsi
    je reduce_proj__take
reduce_proj__step:
    movl 4(%r15,%rdx,4), %edx
    subq $1, %rsi
    jne reduce_proj__step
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
    testq %r13, %r13
    je reduce_proj__ok
reduce_proj__peel:
    cmpb $7, 0(%r15,%rdx,4)
    jne reduce_proj__none
    movl 8(%r15,%rdx,4), %edx
    subq $1, %r13
    jne reduce_proj__peel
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

.globl proj_lazy
.type proj_lazy, @function
proj_lazy:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq %rcx, 0(%rsp)
    movq %rsi, 8(%rsp)
    movq %rdx, 16(%rsp)
    movl %edi, %ebx
    movzbl (%r15,%rbx,4), %eax
    cmpl $5, %eax
    je proj_lazy__app
    cmpl $4, %eax
    jne proj_lazy__none
    xorl %r12d, %r12d
    movl %ebx, %ebp
    jmp proj_lazy__def
proj_lazy__app:
    movl %ebx, %edi
    callq spine_len
    movq %rax, %r12
    movl %edx, %ebp
    cmpb $4, (%r15,%rbp,4)
    jne proj_lazy__none
    cmpq $1, %r12
    je proj_lazy__k1
    cmpq $2, %r12
    jne proj_lazy__def
    movl 12(%r15,%rbp,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne proj_lazy__def
    movl 8(%r15,%rbp,4), %edx
    movzbl 20(%r15,%rdx,4), %eax
    andl $31, %eax
    subl $8, %eax
    jbe proj_lazy__def
    cmpl $14, %eax
    jbe proj_lazy__none
    jmp proj_lazy__def
proj_lazy__k1:
    movl 12(%r15,%rbp,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne proj_lazy__def
    movl 8(%r15,%rbp,4), %edx
    cmpl 8212(%r14), %edx
    je proj_lazy__none
proj_lazy__def:
    movl 8(%r15,%rbp,4), %edi
    callq env_find
    testq %rax, %rax
    je proj_lazy__none
    cmpb $2, 0(%rax)
    jne proj_lazy__none
    movl 12(%r15,%rbp,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne proj_lazy__none
    movl %ebx, %edi
    movl $0, %esi
    callq kr_x_get
    testl %eax, %eax
    jne proj_lazy__none
    movl %ebp, %edi
    callq const_val_at
    movl %eax, %edi
    xorl %esi, %esi
proj_lazy__peel:
    cmpq %r12, %rsi
    je proj_lazy__body
    cmpb $6, (%r15,%rdi,4)
    jne proj_lazy__none
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    jmp proj_lazy__peel
proj_lazy__body:
    cmpb $10, (%r15,%rdi,4)
    je proj_lazy__none
    movl %edi, %edx
    movq %rdi, 24(%rsp)
    movq 8(%rsp), %rdi
    movq 16(%rsp), %rsi
    movq 0(%rsp), %rcx
    callq reduce_proj
    testq %rax, %rax
    je proj_lazy__none
    movl %eax, %r13d
    movq 24(%rsp), %rdi
    cmpb $5, (%r15,%rdi,4)
    jne proj_lazy__khead
    callq spine_len
    movl %edx, %edi
proj_lazy__khead:
    movl 8(%r15,%rdi,4), %edx
    cmpl 8212(%r14), %edx
    je proj_lazy__none
    movzbl 20(%r15,%rdx,4), %eax
    andl $31, %eax
    subl $8, %eax
    jbe proj_lazy__kok
    cmpl $14, %eax
    jbe proj_lazy__none
proj_lazy__kok:
    movl %r13d, %eax
    testq %r12, %r12
    je proj_lazy__closed
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
proj_lazy__buf:
    subq %rcx, %rsp
    movq %rcx, %rbp
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
    callq spine_fill
    movl %r13d, %edi
    leaq (%rsp,%r12,4), %rsi
    movq %r12, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_m
    addq %rbp, %rsp
    subq $9, 64(%r14)
    jb cl_exhausted
    jmp proj_lazy__ret
proj_lazy__closed:
    subq $7, 64(%r14)
    jb cl_exhausted
    jmp proj_lazy__ret
proj_lazy__none:
    xorl %eax, %eax
proj_lazy__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size proj_lazy, .-proj_lazy
