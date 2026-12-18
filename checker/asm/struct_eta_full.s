# @function struct_eta_full

.text
.globl struct_eta_full
.type struct_eta_full, @function
struct_eta_full:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $72, %rsp
    movq %rsp, %rbp
    movl %edi, %ebx
    movl %esi, %esi
    movq %rsi, 0(%rbp)
    movq %rdx, 8(%rbp)
    callq spine_len
    movq %rax, 16(%rbp)
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $4, %ecx
    jne struct_eta_full__false
    movl 12(%r15,%rdx,4), %r12d
    movl 8(%r15,%rdx,4), %edi
    movq %rdi, 24(%rbp)
    callq env_find
    testq %rax, %rax
    je struct_eta_full__false
    cmpb $5, 0(%rax)
    jne struct_eta_full__false
    movl 24(%rax), %ecx
    movl 28(%rax), %esi
    addq %rsi, %rcx
    cmpq %rcx, 16(%rbp)
    jne struct_eta_full__false
    movl 12(%rax), %ecx
    leaq (%rdx,%rcx,8), %r13
    movq 0(%rbp), %rdi
    movl $1, %esi
    movq 8(%rbp), %rdx
    callq infer
    movl %eax, %edi
    movq 8(%rbp), %rsi
    callq whnf
    movl %eax, %edi
    movq %rdi, 56(%rbp)
    callq spine_len
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $4, %ecx
    jne struct_eta_full__false
    movq %rax, 40(%rbp)
    movl 12(%r15,%rdx,4), %esi
    movq %rsi, 64(%rbp)
    movl 8(%r15,%rdx,4), %edi
    movq %rdi, 32(%rbp)
    callq env_find_table
    testq %rax, %rax
    je struct_eta_full__false
    testl $65536, 0(%rdx)
    je struct_eta_full__false
    movl 0(%rax), %esi
    cmpq 24(%rbp), %rsi
    jne struct_eta_full__false
    movl 8(%rax), %esi
    cmpq 40(%rbp), %rsi
    jne struct_eta_full__false
    movl 4(%rax), %esi
    movq %rsi, 48(%rbp)
    movl 12(%rdx), %esi
    leaq (%rcx,%rsi,8), %rsi
    movl (%rsi), %ecx
    movq 64(%rbp), %rdi
    cmpq 8(%r15,%rdi,4), %rcx
    jne struct_eta_full__false
    cmpl (%r13), %ecx
    jne struct_eta_full__false
struct_eta_full__lps:
    testq %rcx, %rcx
    je struct_eta_full__lps_ok
    movl (%rsi,%rcx,4), %edx
    cmpl (%r13,%rcx,4), %edx
    jne struct_eta_full__false
    subq $1, %rcx
    jmp struct_eta_full__lps
struct_eta_full__lps_ok:
    movl %r12d, %edi
    movq 64(%rbp), %rsi
    callq lvl_equiv_list
    cmpl $2, %eax
    je cl_decline
    testl %eax, %eax
    je struct_eta_full__false
    movq 16(%rbp), %rcx
    addq 40(%rbp), %rcx
    addq 48(%rbp), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rcx, %r13
    movl %ebx, %edi
    movq %rsp, %rsi
    movq 16(%rbp), %rdx
    callq spine_fill
    movq 56(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq (%rsp,%rax,4), %rsi
    movq 40(%rbp), %rdx
    callq spine_fill
    movq 40(%rbp), %r12
    cmpq 16(%rbp), %r12
    jbe struct_eta_full__m
    movq 16(%rbp), %r12
struct_eta_full__m:
    movq %rsp, %rdi
    movq 16(%rbp), %rax
    leaq (%rsp,%rax,4), %rsi
    movq %r12, %rdx
    movq 8(%rbp), %rcx
    callq defeq_list
    testl %eax, %eax
    je struct_eta_full__false_buf
    cmpq 40(%rbp), %r12
    jne struct_eta_full__false_buf
    xorl %ebx, %ebx
struct_eta_full__proj:
    cmpq 48(%rbp), %rbx
    je struct_eta_full__proj_done
    movq 32(%rbp), %rdi
    movq %rbx, %rsi
    movq 0(%rbp), %rdx
    callq st_mk_proj
    movq 16(%rbp), %rcx
    addq 40(%rbp), %rcx
    addq %rbx, %rcx
    movl %eax, (%rsp,%rcx,4)
    addq $1, %rbx
    jmp struct_eta_full__proj
struct_eta_full__proj_done:
    movq 16(%rbp), %rbx
    subq %r12, %rbx
    movq %rbx, %rdx
    cmpq 48(%rbp), %rdx
    jbe struct_eta_full__n2
    movq 48(%rbp), %rdx
struct_eta_full__n2:
    leaq (%rsp,%r12,4), %rdi
    movq 16(%rbp), %rax
    addq 40(%rbp), %rax
    leaq (%rsp,%rax,4), %rsi
    movq 8(%rbp), %rcx
    callq defeq_list
    testl %eax, %eax
    je struct_eta_full__false_buf
    cmpq 48(%rbp), %rbx
    jne struct_eta_full__false_buf
    movl $1, %eax
    jmp struct_eta_full__out_buf
struct_eta_full__false_buf:
    xorl %eax, %eax
struct_eta_full__out_buf:
    addq %r13, %rsp
    jmp struct_eta_full__out
struct_eta_full__false:
    xorl %eax, %eax
struct_eta_full__out:
    addq $72, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size struct_eta_full, .-struct_eta_full
