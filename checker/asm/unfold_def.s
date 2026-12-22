# @function unfold_def unfold_whnf_c whnf_core_ua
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
    movl %edi, %edx
    xorl %r12d, %r12d
    cmpb $5, 0(%r15,%rdx,4)
    jne unfold_def__sl_done
unfold_def__sl_loop:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne unfold_def__sl_one
    movl 4(%r15,%rdx,4), %edx
    subq $2, %r12
    cmpb $5, 0(%r15,%rdx,4)
    je unfold_def__sl_loop
unfold_def__sl_done:
    cmpb $4, (%r15,%rdx,4)
    jne unfold_def__none
    movl %edx, %ebp
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je unfold_def__ef0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
unfold_def__ef_k:
    cmpb $2, 0(%rax)
    jne unfold_def__none
    movl 12(%r15,%rbp,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne unfold_def__none
    movl %ebp, %edi
    movl 28(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne unfold_def__cv_k
    callq const_val_at
unfold_def__cv_k:
    testq %r12, %r12
    je unfold_def__ret
    movl %eax, %ebp
    leaq (,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    addq %rcx, %r8
    jae cl_exhausted
unfold_def__buf:
    movq %rsp, %r13
    addq %rcx, %rsp
    movl %ebx, %edi
    leaq (%r13,%r12,4), %rsi
    movq %r12, %rdx
    negq %rdx
unfold_def__wm2f0l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne unfold_def__wm2f0l
    movl %ebp, %eax
    movq %r12, %rbx
unfold_def__mk:
    movl %eax, %edi
    movl (%r13,%rbx,4), %esi
    callq st_mk_app
    addq $1, %rbx
    jne unfold_def__mk
    movq %r13, %rsp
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
unfold_def__sl_one:
    subq $1, %r12
    jmp unfold_def__sl_done
unfold_def__ef0:
    callq env_find
    testq %rax, %rax
    je unfold_def__none
    jmp unfold_def__ef_k
.size unfold_def, .-unfold_def

.globl whnf_core_ua
.type whnf_core_ua, @function
whnf_core_ua:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq %rdx, 0(%rbp)
    movq $0, 8(%rbp)
    movl %edi, %ebx
    movl %edi, %edx
    xorl %r12d, %r12d
    cmpb $5, 0(%r15,%rdx,4)
    jne whnf_core_ua__sl_done
whnf_core_ua__sl_loop:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne whnf_core_ua__sl_one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %r12
    cmpb $5, 0(%r15,%rdx,4)
    je whnf_core_ua__sl_loop
whnf_core_ua__sl_done:
    cmpb $4, (%r15,%rdx,4)
    jne whnf_core_ua__none
    movl %edx, %r13d
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je whnf_core_ua__ef0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
whnf_core_ua__ef_k:
    cmpb $2, 0(%rax)
    jne whnf_core_ua__none
    movl 12(%r15,%r13,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne whnf_core_ua__none
    movl %r13d, %edi
    movl 28(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne whnf_core_ua__cv_k
    callq const_val_at
whnf_core_ua__cv_k:
    testq %r12, %r12
    je whnf_core_ua__k0
    movq %r12, 16(%rbp)
    movq %rax, 32(%rbp)
    leaq 15(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
whnf_core_ua__buf:
    subq %rcx, %rsp
    movq %rcx, 24(%rbp)
    movq %rsp, %r13
    movl %ebx, %ecx
    movq %r13, %rsi
    movq %r12, %rdx
whnf_core_ua__wm:
    movl 8(%r15,%rcx,4), %eax
    movl 4(%r15,%rcx,4), %ecx
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne whnf_core_ua__wm
    movl 32(%rbp), %eax
    xorl %ebx, %ebx
whnf_core_ua__mk:
    movl %eax, %edi
    movl (%r13,%rbx,4), %esi
    callq st_mk_app
    addq $1, %rbx
    cmpq 16(%rbp), %rbx
    jb whnf_core_ua__mk
    movl %eax, %ebx
    xorl %r12d, %r12d
    movq 32(%rbp), %rdi
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core_ua__nl
    subq $3, 64(%r14)
    jb cl_exhausted
    movl %ebx, %edi
    cmpb $0, 1240(%r14)
    jne whnf_core_ua__kw_call
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe whnf_core_ua__kw_t2m
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne whnf_core_ua__kw_hit
whnf_core_ua__kw_miss:
    cmpq $0, 536(%r14)
    je whnf_core_ua__go
whnf_core_ua__kw_call:
    callq kr_wcore_get
    testl %eax, %eax
    je whnf_core_ua__go
whnf_core_ua__kw_hit:
    addq 24(%rbp), %rsp
    movl %eax, %r13d
    jmp whnf_core__finish
whnf_core_ua__kw_t2m:
    movabsq $11400714819323198485, %rax
    imulq %rdi, %rax
    movzbl 1512(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 1496(%r14), %rcx
whnf_core_ua__kw_probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je whnf_core_ua__kw_t2miss
    cmpl %edi, %edx
    je whnf_core_ua__kw_t2hit
    addq $8, %rax
    andq 1504(%r14), %rax
    jmp whnf_core_ua__kw_probe
whnf_core_ua__kw_t2hit:
    shrq $32, %rdx
    movl %edx, %eax
    testl %eax, %eax
    jne whnf_core_ua__kw_hit
    jmp whnf_core_ua__kw_miss
whnf_core_ua__kw_t2miss:
    xorl %eax, %eax
    jmp whnf_core_ua__kw_miss
whnf_core_ua__go:
    movq 32(%rbp), %rdi
    jmp whnf_core__ns_lam
whnf_core_ua__k0:
    movl %eax, %edi
    jmp whnf_core_ua__tail
whnf_core_ua__nl:
    addq 24(%rbp), %rsp
    movl %ebx, %edi
whnf_core_ua__tail:
    movq 0(%rbp), %rdx
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    subq $1, 64(%r14)
    jb cl_exhausted
    xorl %esi, %esi
    jmp whnf_core
whnf_core_ua__none:
    xorl %eax, %eax
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
whnf_core_ua__sl_one:
    addq $1, %r12
    jmp whnf_core_ua__sl_done
whnf_core_ua__ef0:
    callq env_find
    testq %rax, %rax
    je whnf_core_ua__none
    jmp whnf_core_ua__ef_k
.size whnf_core_ua, .-whnf_core_ua
.globl unfold_whnf_c
.type unfold_whnf_c, @function
unfold_whnf_c:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdx
    movl %edi, %ebx
    movl %edi, %edx
    xorl %r12d, %r12d
    cmpb $5, 0(%r15,%rdx,4)
    jne unfold_whnf_c__sl_done
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb unfold_whnf_c__sl_loop
    cmpq $1104, %r8
    jb unfold_whnf_c__sl_loop
    subq $1104, %rsp
    leaq 1024(%rsp), %r9
unfold_whnf_c__w2:
    movl 8(%r15,%rdx,4), %eax
    movl %eax, -4(%r9)
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne unfold_whnf_c__w_one
    movl 8(%r15,%rdx,4), %eax
    movl %eax, -8(%r9)
    movl 4(%r15,%rdx,4), %edx
    subq $8, %r9
    cmpq %rsp, %r9
    je unfold_whnf_c__w_back
    cmpb $5, 0(%r15,%rdx,4)
    je unfold_whnf_c__w2
unfold_whnf_c__w_done:
    leaq 1024(%rsp), %r12
    subq %r9, %r12
    shrq $2, %r12
    movl %edx, %ebp
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je unfold_whnf_c__w_back
    movl 28(%r15,%rbp,4), %eax
    testl %eax, %eax
    je unfold_whnf_c__w_back
    movl %eax, %ebp
    cmpb $6, (%r15,%rbp,4)
    jne unfold_whnf_c__w_back
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq 95(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rcx, %r13
    subq $1104, %rcx
    subq %rcx, %rsp
    jmp unfold_whnf_c__lbody
unfold_whnf_c__w_one:
    subq $4, %r9
    jmp unfold_whnf_c__w_done
unfold_whnf_c__w_back:
    addq $1104, %rsp
    movl %ebx, %edx
    xorl %r12d, %r12d
unfold_whnf_c__sl_loop:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne unfold_whnf_c__sl_one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %r12
    cmpb $5, 0(%r15,%rdx,4)
    je unfold_whnf_c__sl_loop
unfold_whnf_c__sl_done:
    movl %edx, %ebp
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je unfold_whnf_c__ef0
unfold_whnf_c__ef_k:
    movl 28(%r15,%rbp,4), %eax
    testl %eax, %eax
    jne unfold_whnf_c__cv_k
    movl %ebp, %edi
    callq const_val_at
unfold_whnf_c__cv_k:
    movl %eax, %ebp
    testq %r12, %r12
    je unfold_whnf_c__tail_v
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
    jmp unfold_whnf_c__tail_v
unfold_whnf_c__lam:
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq 95(,%r12,4), %rcx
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
    leaq -80(%rsp,%r13), %rsi
    leaq 0(,%r12,4), %rdx
    subq %rdx, %rsi
    movq %rsi, %r9
    movq %r12, %rdx
unfold_whnf_c__wm2f2l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne unfold_whnf_c__wm2f2l
unfold_whnf_c__lbody:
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
    leaq (%r9,%rsi,4), %rsi
    xorl %ecx, %ecx
    callq inst_rev_range_m
    subq %r12, %rbx
    je unfold_whnf_c__lam_free
    leaq -80(%rsp,%r13), %rbp
unfold_whnf_c__mk:
    movl %eax, %edi
    movl (%rbp,%rbx,4), %esi
    callq st_mk_app
    addq $1, %rbx
    jne unfold_whnf_c__mk
unfold_whnf_c__lam_free:
    addq %r13, %rsp
unfold_whnf_c__tail_v:
    movl %eax, %edi
unfold_whnf_c__tail:
    movl $1, %esi
    popq %rdx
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
unfold_whnf_c__sl_one:
    addq $1, %r12
    jmp unfold_whnf_c__sl_done
unfold_whnf_c__ef0:
    callq env_find
    testq %rax, %rax
    je unfold_whnf_c__none
    jmp unfold_whnf_c__ef_k
.size unfold_whnf_c, .-unfold_whnf_c
