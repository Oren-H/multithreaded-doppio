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
    movl %edi, %r8d
    xorl %r9d, %r9d
    cmpb $5, (%r15,%r8,4)
    jne whnf_core_ua__sl_done
whnf_core_ua__sl_loop:
    movl 4(%r15,%r8,4), %r8d
    cmpb $5, (%r15,%r8,4)
    jne whnf_core_ua__sl_one
    movl 4(%r15,%r8,4), %r8d
    addq $2, %r9
    cmpb $5, (%r15,%r8,4)
    je whnf_core_ua__sl_loop
whnf_core_ua__sl_done:
    cmpb $4, (%r15,%r8,4)
    jne whnf_core_ua__none0
    movl 8(%r15,%r8,4), %ecx
    movl 16(%r15,%rcx,4), %eax
    testl %eax, %eax
    je whnf_core_ua__ef0
    movq 1248(%r14), %r10
    leaq (%r10,%rax,8), %rax
    cmpb $2, (%rax)
    jne whnf_core_ua__none0
    movl 12(%r15,%r8,4), %ecx
    movl 12(%rax), %esi
    movl (%r10,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne whnf_core_ua__none0
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq %rdx, 0(%rbp)
    movq $0, 8(%rbp)
    movl %edi, %ebx
    movq %r9, %r12
    movl %r8d, %r13d
whnf_core_ua__fr_k:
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
    movq 32(%rbp), %rdi
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core_ua__nl
    subq $4, 64(%r14)
    jb cl_exhausted
    movl 8(%r15,%rdi,4), %edi
    movl $1, %esi
    cmpq %r12, %rsi
    je whnf_core_ua__peel_end
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core_ua__peel_end
whnf_core_ua__peel_l:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    cmpq %r12, %rsi
    je whnf_core_ua__peel_end
    cmpb $6, (%r15,%rdi,4)
    je whnf_core_ua__peel_l
whnf_core_ua__peel_end:
    movq %rsi, %rdx
    leaq (%r13,%rsi,4), %rsi
    xorl %ecx, %ecx
    cmpw $0, 2(%r15,%rbx,4)
    movq %rdx, %rbx
    jne whnf_core_ua__beta_open
    callq inst_rev_range_c
whnf_core_ua__beta_put:
    cmpq %r12, %rbx
    je whnf_core_ua__peel_done
    movl %eax, %edi
    movq %r13, %rsi
    movq %rbx, %rdx
    movq %r12, %rcx
    callq mk_app_n
whnf_core_ua__peel_done:
    addq 24(%rbp), %rsp
    movl %eax, %ebx
    xorl %r12d, %r12d
    jmp whnf_core__loop
whnf_core_ua__beta_open:
    callq inst_rev_range_m
    jmp whnf_core_ua__beta_put
whnf_core_ua__k0:
    movl %eax, %edi
    jmp whnf_core_ua__tail
whnf_core_ua__nl:
    movq %r13, %rsi
    xorl %edx, %edx
    movq %r12, %rcx
    callq mk_app_n
    addq 24(%rbp), %rsp
    movl %eax, %edi
whnf_core_ua__tail:
    movq 0(%rbp), %rdx
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    subq $2, 64(%r14)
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
whnf_core_ua__none0:
    xorl %eax, %eax
    retq
whnf_core_ua__sl_one:
    addq $1, %r9
    jmp whnf_core_ua__sl_done
whnf_core_ua__ef0:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq %rdx, (%rbp)
    movq $0, 8(%rbp)
    movl %edi, %ebx
    movq %r9, %r12
    movl %r8d, %r13d
    movl %ecx, %edi
    callq env_find
    testq %rax, %rax
    je whnf_core_ua__none
    cmpb $2, (%rax)
    jne whnf_core_ua__none
    movl 12(%r15,%r13,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne whnf_core_ua__none
    jmp whnf_core_ua__fr_k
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
    je unfold_whnf_c__w_raw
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
    movq $-1, %r10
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
    subq %r12, %rsi
    je unfold_whnf_c__peel_end
    cmpb $6, (%r15,%rdi,4)
    jne unfold_whnf_c__peel_end
unfold_whnf_c__peel:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    je unfold_whnf_c__peel_end
    cmpb $6, (%r15,%rdi,4)
    je unfold_whnf_c__peel
unfold_whnf_c__peel_end:
    addq %r12, %rsi
    cmpb $5, (%r15,%rdi,4)
    jne unfold_whnf_c__inst
    movl 4(%r15,%rdi,4), %eax
unfold_whnf_c__look:
    cmpb $5, (%r15,%rax,4)
    jne unfold_whnf_c__look_h
    movl 4(%r15,%rax,4), %eax
    jmp unfold_whnf_c__look
unfold_whnf_c__look_h:
    cmpb $4, (%r15,%rax,4)
    jne unfold_whnf_c__look_o
    movl 8(%r15,%rax,4), %ecx
    movl 16(%r15,%rcx,4), %ecx
    testl %ecx, %ecx
    je unfold_whnf_c__inst
    movq 1248(%r14), %rdx
    cmpb $6, (%rdx,%rcx,8)
    jne unfold_whnf_c__look_d
unfold_whnf_c__look_go:
    cmpw $0, 2(%r15,%rbx,4)
    jne unfold_whnf_c__inst
    cmpw $0, 2(%r15,%rbp,4)
    jne unfold_whnf_c__inst
    movq %rdi, -80(%rsp,%r13)
    movq %rsi, -72(%rsp,%r13)
    movq %r9, -64(%rsp,%r13)
    movq %rsi, %rdx
    movq %r9, %rsi
    movq %r12, %rcx
    movq 0(%rsp,%r13), %r8
    xorl %r11d, %r11d
    callq wm_core
    testl %eax, %eax
    jne unfold_whnf_c__core
    movq -80(%rsp,%r13), %rdi
    movq -72(%rsp,%r13), %rsi
    movq -64(%rsp,%r13), %r9
    jmp unfold_whnf_c__inst
unfold_whnf_c__look_o:
    cmpb $6, (%r15,%rax,4)
    je unfold_whnf_c__look_go
unfold_whnf_c__inst:
    movq %rsi, %rdx
    leaq (%r9,%rsi,4), %rsi
    xorl %ecx, %ecx
    cmpw $0, 2(%r15,%rbx,4)
    movq %rdx, %rbx
    jne unfold_whnf_c__beta_open
    callq inst_rev_range_c
unfold_whnf_c__beta_put:
unfold_whnf_c__insted:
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
unfold_whnf_c__beta_open:
    callq inst_rev_range_m
    jmp unfold_whnf_c__beta_put
unfold_whnf_c__core:
    addq %r13, %rsp
    popq %rdx
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
unfold_whnf_c__look_d:
    leaq (%rdx,%rcx,8), %r8
    cmpb $2, (%r8)
    jne unfold_whnf_c__inst
    movl 8(%r15,%rax,4), %ecx
    testb $24, 20(%r15,%rcx,4)
    jne unfold_whnf_c__inst
    movzbl 1(%r8), %eax
    movl $1, %ecx
    cmpl $1, %eax
    je unfold_whnf_c__look_ab
    cmpl $2, %eax
    jne unfold_whnf_c__look_c
    movl $1, %ecx
    shlq $32, %rcx
    addq 24(%r8), %rcx
    jmp unfold_whnf_c__look_c
unfold_whnf_c__look_ab:
    movl $2, %ecx
    shlq $32, %rcx
unfold_whnf_c__look_c:
    cmpq %r10, %rcx
    jbe unfold_whnf_c__inst
    jmp unfold_whnf_c__look_go
unfold_whnf_c__w_raw:
    movl 16(%r15,%rdi,4), %ecx
    movq 1248(%r14), %r8
    leaq (%r8,%rcx,8), %r8
    movl 20(%r8), %ebp
    cmpb $6, (%r15,%rbp,4)
    jne unfold_whnf_c__w_back
    testl $512, (%r15,%rbp,4)
    je unfold_whnf_c__w_back
    cmpw $0, 2(%r15,%rbp,4)
    jne unfold_whnf_c__w_back
    cmpw $0, 2(%r15,%rbx,4)
    jne unfold_whnf_c__w_back
    imulq $-1640531535, %rdx, %rcx
    shrq $13, %rcx
    andq $65528, %rcx
    addq %r14, %rcx
    cmpl %edx, 2785280(%rcx)
    jne unfold_whnf_c__w_first
    cmpl $3, 2785284(%rcx)
    jae unfold_whnf_c__w_back
    addl $1, 2785284(%rcx)
    jmp unfold_whnf_c__w_go
unfold_whnf_c__w_first:
    movl %edx, 2785280(%rcx)
    movl $1, 2785284(%rcx)
unfold_whnf_c__w_go:
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq 95(,%r12,4), %rcx
    andq $-16, %rcx
    movq %rcx, %r13
    subq $1104, %rcx
    subq %rcx, %rsp
    movq %rdx, -56(%rsp,%r13)
    movl 8(%r15,%rbp,4), %edi
    movl $1, %esi
    subq %r12, %rsi
    je unfold_whnf_c__r_peel_end
    cmpb $6, (%r15,%rdi,4)
    jne unfold_whnf_c__r_peel_end
unfold_whnf_c__r_peel:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    je unfold_whnf_c__r_peel_end
    cmpb $6, (%r15,%rdi,4)
    je unfold_whnf_c__r_peel
unfold_whnf_c__r_peel_end:
    addq %r12, %rsi
    cmpb $5, (%r15,%rdi,4)
    jne unfold_whnf_c__r_inst
    movl 4(%r15,%rdi,4), %eax
unfold_whnf_c__r_look:
    cmpb $5, (%r15,%rax,4)
    jne unfold_whnf_c__r_look_h
    movl 4(%r15,%rax,4), %eax
    jmp unfold_whnf_c__r_look
unfold_whnf_c__r_look_h:
    cmpb $4, (%r15,%rax,4)
    jne unfold_whnf_c__r_look_o
    movl 8(%r15,%rax,4), %ecx
    movl 16(%r15,%rcx,4), %ecx
    testl %ecx, %ecx
    je unfold_whnf_c__r_inst
    movq 1248(%r14), %rdx
    cmpb $6, (%rdx,%rcx,8)
    jne unfold_whnf_c__r_look_d
unfold_whnf_c__r_look_go:
    movq %rdi, -80(%rsp,%r13)
    movq %rsi, -72(%rsp,%r13)
    movq %r9, -64(%rsp,%r13)
    movq %rsi, %rdx
    movq %r9, %rsi
    movq %r12, %rcx
    movq 0(%rsp,%r13), %r8
    movq -56(%rsp,%r13), %r11
    callq wm_core
    testl %eax, %eax
    jne unfold_whnf_c__core
    movq -80(%rsp,%r13), %rdi
    movq -72(%rsp,%r13), %rsi
    movq -64(%rsp,%r13), %r9
    jmp unfold_whnf_c__r_inst
unfold_whnf_c__r_look_o:
    cmpb $6, (%r15,%rax,4)
    je unfold_whnf_c__r_look_go
unfold_whnf_c__r_inst:
    movq %rsi, %rbx
    movq %rsi, %rdx
    leaq (%r9,%rsi,4), %rsi
    movq -56(%rsp,%r13), %rcx
    callq inst_lr
    jmp unfold_whnf_c__insted
unfold_whnf_c__r_look_d:
    leaq (%rdx,%rcx,8), %r8
    cmpb $2, (%r8)
    jne unfold_whnf_c__r_inst
    movl 8(%r15,%rax,4), %ecx
    testb $24, 20(%r15,%rcx,4)
    jne unfold_whnf_c__r_inst
    movzbl 1(%r8), %eax
    movl $1, %ecx
    cmpl $1, %eax
    je unfold_whnf_c__r_look_ab
    cmpl $2, %eax
    jne unfold_whnf_c__r_look_c
    movl $1, %ecx
    shlq $32, %rcx
    addq 24(%r8), %rcx
    jmp unfold_whnf_c__r_look_c
unfold_whnf_c__r_look_ab:
    movl $2, %ecx
    shlq $32, %rcx
unfold_whnf_c__r_look_c:
    cmpq %r10, %rcx
    jbe unfold_whnf_c__r_inst
    jmp unfold_whnf_c__r_look_go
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
