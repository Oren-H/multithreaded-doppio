# @function unfold_def unfold_whnf_c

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
    cmpb $4, (%r15,%rdx,4)
    jne unfold_def__none
    movq %rax, %r12
    movl %edx, %ebp
    movl 8(%r15,%rdx,4), %edi
    callq env_find
    testq %rax, %rax
    je unfold_def__none
    cmpb $2, 0(%rax)
    jne unfold_def__none
    movl 12(%r15,%rbp,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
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
unfold_def__wm2f0l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne unfold_def__wm2f0l
    movl %ebp, %eax
    xorl %ebx, %ebx
unfold_def__mk:
    movl %eax, %edi
    movl (%rsp,%rbx,4), %esi
    callq st_mk_app
    addq $1, %rbx
    cmpq %r12, %rbx
    jne unfold_def__mk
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

.globl unfold_whnf_c
.type unfold_whnf_c, @function
unfold_whnf_c:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdx, 0(%rsp)
    movl %edi, %ebx
    callq spine_len
    cmpb $4, (%r15,%rdx,4)
    jne unfold_whnf_c__none
    movq %rax, %r12
    movl %edx, %ebp
    movl 8(%r15,%rdx,4), %edi
    callq env_find
    testq %rax, %rax
    je unfold_whnf_c__none
    cmpb $2, 0(%rax)
    jne unfold_whnf_c__none
    movl 12(%r15,%rbp,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne unfold_whnf_c__none
    movl %ebp, %edi
    callq const_val_at
    movl %eax, %ebp
    movl %eax, %edi
    testq %r12, %r12
    je unfold_whnf_c__tail
    cmpb $6, (%r15,%rbp,4)
    je unfold_whnf_c__lam
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
unfold_whnf_c__buf:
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
    movl %eax, %edi
    jmp unfold_whnf_c__tail
unfold_whnf_c__lam:
    subq $2, 64(%r14)
    jb cl_exhausted
    subq $80, %rsp
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
unfold_whnf_c__buf_lam:
    subq %rcx, %rsp
    movq %rcx, %r13
    movl %ebx, %edi
    movq %rsp, %rsi
    movq %r12, %rdx
unfold_whnf_c__wm2f2l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne unfold_whnf_c__wm2f2l
    movl 8(%r15,%rbp,4), %edi
    movl $1, %esi
    cmpq %r12, %rsi
    je unfold_whnf_c__peel_end
    cmpb $6, (%r15,%rdi,4)
    jne unfold_whnf_c__peel_end
unfold_whnf_c__peel:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    cmpq %r12, %rsi
    je unfold_whnf_c__peel_end
    cmpb $6, (%r15,%rdi,4)
    je unfold_whnf_c__peel
unfold_whnf_c__peel_end:
    movq %rsi, %rbx
    movq %rsi, %rdx
    movq %rsp, %rax
    leaq (%rax,%rsi,4), %rsi
    xorl %ecx, %ecx
    callq inst_rev_range_m
    cmpq %r12, %rbx
    je unfold_whnf_c__lam_free
unfold_whnf_c__mk:
    movl %eax, %edi
    movl (%rsp,%rbx,4), %esi
    callq st_mk_app
    addq $1, %rbx
    cmpq %r12, %rbx
    jne unfold_whnf_c__mk
unfold_whnf_c__lam_free:
    addq %r13, %rsp
    addq $80, %rsp
    movl %eax, %edi
unfold_whnf_c__tail:
    movl $1, %esi
    movq 0(%rsp), %rdx
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp whnf_core
unfold_whnf_c__none:
    xorl %eax, %eax
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size unfold_whnf_c, .-unfold_whnf_c
