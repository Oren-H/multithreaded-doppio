# @function iota_rec
.text
.globl iota_rec
.type iota_rec, @function
iota_rec:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $216, %rsp
    movq %rsp, %rbp
    movq %rdi, 0(%rbp)
    movq %rsi, 8(%rbp)
    movq %rdx, 16(%rbp)
    movq %rcx, 24(%rbp)
    movq %r9, 40(%rbp)
    movl 24(%rdi), %eax
    movq %rax, 48(%rbp)
    movl 28(%rdi), %eax
    movq %rax, 56(%rbp)
    xorl %eax, %eax
    testl $256, 0(%rdi)
    setne %al
    movq %rax, 192(%rbp)
    movl 16(%rdi), %eax
    movq 48(%rbp), %rcx
    addq $1, %rcx
iota_rec__peel:
    cmpb $7, 0(%r15,%rax,4)
    jne iota_rec__none
    movl 8(%r15,%rax,4), %eax
    subq $1, %rcx
    jne iota_rec__peel
    movq 48(%rbp), %rax
    movq 24(%rbp), %rcx
    movl (%rcx,%rax,4), %edx
    movq 0(%rbp), %rdi
    movq 8(%rbp), %rsi
    movq 40(%rbp), %rcx
    callq prepare_major
    testq %rdx, %rdx
    je iota_rec__none
    movl %eax, %eax
    movq %rax, 64(%rbp)
    movq %rdx, 72(%rbp)
    movq %rcx, 80(%rbp)
    movl 24(%rdx), %ecx
    movq %rcx, 104(%rbp)
    movl %eax, %edi
    callq spine_len
    movq %rax, 128(%rbp)
    movq %rdx, 88(%rbp)
    movl 8(%r15,%rdx,4), %edx
    movq 0(%rbp), %rax
    movl 32(%rax), %ecx
    movl 36(%rax), %esi
    movq 8(%rbp), %rdi
    leaq (%rdi,%rsi,8), %rsi
iota_rec__rule:
    testq %rcx, %rcx
    je iota_rec__none
    cmpl 0(%rsi), %edx
    je iota_rec__found
    addq $16, %rsi
    subq $1, %rcx
    jmp iota_rec__rule
iota_rec__found:
    movq %rsi, 96(%rbp)
    movl 4(%rsi), %eax
    movq %rax, 112(%rbp)
    addq 104(%rbp), %rax
    cmpq 128(%rbp), %rax
    jne iota_rec__none
    movq 128(%rbp), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
iota_rec__room1:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 120(%rbp)
    movl 64(%rbp), %edi
    movq %rsp, %rsi
    movq 128(%rbp), %rdx
    callq spine_fill
    movq 96(%rbp), %rsi
    movl 12(%rsi), %eax
    xorl %r10d, %r10d
    testl %eax, %eax
    je iota_rec__fire0
    movq 8(%rbp), %r10
    leaq (%r10,%rax,8), %r10
iota_rec__fire0:
    testq %r10, %r10
    jne iota_rec__nlev
    movq 72(%rbp), %rax
    movl 12(%rax), %eax
    movq 80(%rbp), %rcx
    movl (%rcx,%rax,8), %r12d
    jmp iota_rec__nocert
iota_rec__nlev:
    movl 4(%r10), %r12d
iota_rec__nocert:
    cmpq $0, 192(%rbp)
    jne iota_rec__ok
    movq 72(%rbp), %rax
    movl 20(%rax), %edi
    callq env_find
    testq %rax, %rax
    je iota_rec__case3
    cmpb $4, 0(%rax)
    jne iota_rec__case3
    testl $131072, 0(%rax)
    je iota_rec__case3
    movl 12(%rax), %ecx
    movl (%rdx,%rcx,8), %ecx
    cmpq %r12, %rcx
    je iota_rec__ok
iota_rec__case3:
    movq %r10, 136(%rbp)
    movq (%rbp), %rax
    movl 12(%rax), %eax
    movq 8(%rbp), %rcx
    leaq 4(%rcx,%rax,8), %rax
    movq %rax, 200(%rbp)
    movq 16(%rbp), %rax
    movl 8(%r15,%rax,4), %eax
    movq %rax, 208(%rbp)
    movq %r12, 152(%rbp)
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
iota_rec__room2:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 144(%rbp)
    xorl %ebx, %ebx
    movq 136(%rbp), %rax
    testq %rax, %rax
    jne iota_rec__cp
iota_rec__lp:
    cmpq %r12, %rbx
    je iota_rec__subst
    movq 72(%rbp), %rax
    movl 12(%rax), %eax
    movq 80(%rbp), %rcx
    leaq (%rcx,%rax,8), %rcx
    movl 4(%rcx,%rbx,4), %edi
    callq st_mk_lparam
    movq 144(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__lp
iota_rec__cp:
    cmpq %r12, %rbx
    je iota_rec__subst
    movl 8(%rax,%rbx,4), %edx
    movq 144(%rbp), %rcx
    movl %edx, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__cp
iota_rec__subst:
    xorl %ebx, %ebx
iota_rec__sub:
    cmpq %r12, %rbx
    je iota_rec__case
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,4), %rsi
    movq 208(%rbp), %rdx
    movq 144(%rbp), %rcx
    movl (%rcx,%rbx,4), %ecx
    callq lvl_subst
    movq 144(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__sub
iota_rec__case:
    xorl %edi, %edi
    movq 72(%rbp), %rax
    movl 20(%rax), %esi
    movq 144(%rbp), %rdx
    movq %r12, %rcx
    movq 40(%rbp), %r8
    callq asks_case_at
    testl %eax, %eax
    je iota_rec__ok
    movq 88(%rbp), %rax
    movl 12(%r15,%rax,4), %r13d
    movl 8(%r15,%r13,4), %eax
    movq %rax, 184(%rbp)
    xorl %ebx, %ebx
iota_rec__leq:
    cmpq %r12, %rbx
    je iota_rec__leqend
    cmpq 184(%rbp), %rbx
    je iota_rec__leqend
    leaq 16(%r15,%r13,4), %rax
    movl (%rax,%rbx,4), %edi
    movq 144(%rbp), %rax
    movl (%rax,%rbx,4), %esi
    callq lvl_equiv
    cmpl $2, %eax
    je cl_decline
    testl %eax, %eax
    je iota_rec__none
    addq $1, %rbx
    jmp iota_rec__leq
iota_rec__leqend:
    cmpq 184(%rbp), %r12
    jne iota_rec__none
    movq 136(%rbp), %rax
    testq %rax, %rax
    je iota_rec__cplain
    cmpb $1, 0(%rax)
    jne iota_rec__cplain
    movl 4(%rax), %ecx
    leaq 7(,%rcx,4), %rcx
    andq $-8, %rcx
    leaq 8(%rax,%rcx), %r13
    movl (%r13), %ecx
    movq %rcx, 168(%rbp)
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
iota_rec__room3:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    movq %rsp, 160(%rbp)
    xorl %ebx, %ebx
iota_rec__pin:
    cmpq 168(%rbp), %rbx
    je iota_rec__deq
    movq 200(%rbp), %rdi
    movq 16(%rbp), %rax
    leaq 16(%r15,%rax,4), %rsi
    movq 208(%rbp), %rdx
    movl 4(%r13,%rbx,4), %ecx
    callq inst_lparams
    movl %eax, %edi
    movq 24(%rbp), %rsi
    movq 56(%rbp), %rdx
    movq 48(%rbp), %rcx
    addq $1, %rcx
    cmpq %rcx, %rdx
    jbe iota_rec__pinmin
    movq %rcx, %rdx
iota_rec__pinmin:
    movq 56(%rbp), %rcx
    testq %rcx, %rcx
    je iota_rec__pint
    subq $1, %rcx
iota_rec__pint:
    callq inst_spine
    movq 160(%rbp), %rcx
    movl %eax, (%rcx,%rbx,4)
    addq $1, %rbx
    jmp iota_rec__pin
iota_rec__cplain:
    movq 24(%rbp), %rax
    movq %rax, 160(%rbp)
    movq 104(%rbp), %rax
    movq 48(%rbp), %rcx
    addq $1, %rcx
    cmpq %rcx, %rax
    jbe iota_rec__cpmin
    movq %rcx, %rax
iota_rec__cpmin:
    movq %rax, 168(%rbp)
iota_rec__deq:
    movq 120(%rbp), %rdi
    movq 160(%rbp), %rsi
    movq 104(%rbp), %rdx
    cmpq 168(%rbp), %rdx
    jbe iota_rec__deqmin
    movq 168(%rbp), %rdx
iota_rec__deqmin:
    movq 40(%rbp), %rcx
    callq defeq_list
    testl %eax, %eax
    je iota_rec__none
    movq 104(%rbp), %rax
    cmpq 168(%rbp), %rax
    jne iota_rec__none
    movl 88(%rbp), %edi
    callq const_ty_at
    movl %eax, %eax
    movq %rax, 176(%rbp)
    movl %eax, %edi
    movq 120(%rbp), %rsi
    movq 128(%rbp), %rdx
    movq 40(%rbp), %rcx
    callq iota_certs_full
    testl %eax, %eax
    je iota_rec__none
    movq 48(%rbp), %rax
    cmpq 56(%rbp), %rax
    je iota_rec__ok
    movq 176(%rbp), %rdi
    movq 120(%rbp), %rsi
    movq 104(%rbp), %rdx
    shlq $32, %rdx
    orq 128(%rbp), %rdx
    movq 56(%rbp), %rax
    movq 24(%rbp), %rcx
    leaq (%rcx,%rax,4), %rcx
    movq 48(%rbp), %r8
    subq %rax, %r8
    jae iota_rec__nidx
    xorl %r8d, %r8d
iota_rec__nidx:
    movq 40(%rbp), %r9
    callq iota_index_ok
    testl %eax, %eax
    je iota_rec__none
iota_rec__ok:
    movq 0(%rbp), %rax
    movl 8(%rax), %edi
    movq 88(%rbp), %rcx
    movl 8(%r15,%rcx,4), %esi
    movq 16(%rbp), %rdx
    callq rule_body_at
    movl %eax, %eax
    movq %rax, 184(%rbp)
    movq 56(%rbp), %r12
    movq 48(%rbp), %rax
    addq $1, %rax
    cmpq %rax, %r12
    jbe iota_rec__pmin
    movq %rax, %r12
iota_rec__pmin:
    movq 112(%rbp), %r13
    leaq (%r12,%r13), %rcx
    leaq 15(,%rcx,4), %rcx
    andq $-16, %rcx
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
iota_rec__room4:
    cmpq %rcx, %rax
    jb cl_exhausted
    subq %rcx, %rsp
    xorl %ebx, %ebx
    movq 24(%rbp), %rsi
    cmpq %r12, %rbx
    je iota_rec__vm
iota_rec__va:
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rsp,%rbx,4)
    addq $1, %rbx
    cmpq %r12, %rbx
    jne iota_rec__va
iota_rec__vm:
    movq 120(%rbp), %rsi
    movq 104(%rbp), %rax
    leaq (%rsi,%rax,4), %rsi
    leaq (%rsp,%r12,4), %rdi
    xorl %ebx, %ebx
    cmpq %r13, %rbx
    je iota_rec__go
iota_rec__vb:
    movl (%rsi,%rbx,4), %eax
    movl %eax, (%rdi,%rbx,4)
    addq $1, %rbx
    cmpq %r13, %rbx
    jne iota_rec__vb
iota_rec__go:
    movl 184(%rbp), %edi
    leaq (%r12,%r13), %rdx
    leaq (%rsp,%rdx,4), %rsi
    xorl %ecx, %ecx
    callq inst_rev_range_m
    movl %eax, %eax
    jmp iota_rec__ret
iota_rec__none:
    xorl %eax, %eax
iota_rec__ret:
    movq %rbp, %rsp
    addq $216, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size iota_rec, .-iota_rec
