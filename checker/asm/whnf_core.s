# @function whnf_core

.text
.globl whnf_core
.type whnf_core, @function
whnf_core:
    subq $2, 64(%r14)
    jb cl_exhausted
    movzbl (%r15,%rdi,4), %eax
    cmpl $5, %eax
    je whnf_core__fa
    cmpl $11, %eax
    je whnf_core__eproj
    cmpl $8, %eax
    je whnf_core__slow
    cmpl $1, %eax
    je whnf_core__slow
    movl %edi, %eax
    retq
whnf_core__fa:
    movq %rdx, %r9
    movl %edi, %edx
    xorl %eax, %eax
whnf_core__fa_loop:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne whnf_core__fa_one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %rax
    cmpb $5, 0(%r15,%rdx,4)
    je whnf_core__fa_loop
whnf_core__fa_head:
    cmpb $4, 0(%r15,%rdx,4)
    jne whnf_core__fa_np
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je whnf_core__fa_slow
    movq 1248(%r14), %r11
    cmpb $6, 0(%r11,%r10,8)
    je whnf_core__fa_slow
    movl %edi, %eax
    retq
whnf_core__fa_one:
    leaq 1(%rax), %rax
    cmpb $4, 0(%r15,%rdx,4)
    jne whnf_core__fa_np
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je whnf_core__fa_slow
    movq 1248(%r14), %r11
    cmpb $6, 0(%r11,%r10,8)
    je whnf_core__fa_slow
    movl %edi, %eax
    retq
whnf_core__fa_np:
    testl %esi, %esi
    je whnf_core__fa_slow
    cmpb $11, 0(%r15,%rdx,4)
    jne whnf_core__fa_slow
    movl 12(%r15,%rdx,4), %ecx
whnf_core__fa_np_walk:
    cmpb $5, 0(%r15,%rcx,4)
    jne whnf_core__fa_np_head
whnf_core__fa_np_walk_l:
    movl 4(%r15,%rcx,4), %ecx
    cmpb $5, 0(%r15,%rcx,4)
    je whnf_core__fa_np_walk_l
whnf_core__fa_np_head:
    cmpb $4, 0(%r15,%rcx,4)
    jne whnf_core__fa_slow
    movl 8(%r15,%rcx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je whnf_core__fa_slow
    movq 1248(%r14), %r11
    cmpb $5, 0(%r11,%r10,8)
    je whnf_core__fa_slow
    cmpb $6, 0(%r11,%r10,8)
    je whnf_core__fa_slow
    subq $4, 64(%r14)
    jb cl_exhausted
    leaq -160(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    movl %edi, %eax
    retq
whnf_core__fa_slow:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq $0, 80(%rbp)
    movq %r9, 0(%rbp)
    movl %esi, %esi
    movq %rsi, 8(%rbp)
    movl %edi, %ebx
    xorl %r12d, %r12d
    jmp whnf_core__app_k
whnf_core__eproj:
    testl %esi, %esi
    je whnf_core__slow_proj
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 12(%r15,%rdi,4), %ecx
whnf_core__eps_walk:
    cmpb $5, 0(%r15,%rcx,4)
    jne whnf_core__eps_head
whnf_core__eps_walk_l:
    movl 4(%r15,%rcx,4), %ecx
    cmpb $5, 0(%r15,%rcx,4)
    je whnf_core__eps_walk_l
whnf_core__eps_head:
    cmpb $4, 0(%r15,%rcx,4)
    jne whnf_core__eps_try
    movl 8(%r15,%rcx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je whnf_core__eps_try
    movq 1248(%r14), %r11
    cmpb $5, 0(%r11,%r10,8)
    je whnf_core__eps_try
    cmpb $6, 0(%r11,%r10,8)
    je whnf_core__eps_try
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq -32(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    movl %edi, %eax
    retq
whnf_core__eps_try:
    pushq %rbx
    subq $16, %rsp
    movq %rdx, 0(%rsp)
    movl %esi, 8(%rsp)
    movl %edi, %ebx
    movl 12(%r15,%rdi,4), %edi
    movl $1, %esi
    callq whnf_core
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movq 0(%rsp), %rcx
    callq reduce_proj
    testq %rax, %rax
    jne whnf_core__eproj_more
    movl %ebx, %eax
    addq $16, %rsp
    popq %rbx
    retq
whnf_core__eproj_more:
    movq 0(%rsp), %rdx
    movl 8(%rsp), %esi
    addq $16, %rsp
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq $0, 80(%rbp)
    movq %rdx, 0(%rbp)
    movl %esi, %esi
    movq %rsi, 8(%rbp)
    movl %eax, %ebx
    xorl %r12d, %r12d
    jmp whnf_core__loop
whnf_core__slow_proj:
    cmpb $0, 1240(%r14)
    jne whnf_core__sp_frame
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne whnf_core__sp_kept
whnf_core__sp_frame:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq $0, 80(%rbp)
    movq %rdx, 0(%rbp)
    movl %esi, %esi
    movq %rsi, 8(%rbp)
    movl %edi, %ebx
    xorl %r12d, %r12d
    cmpb $0, 1240(%r14)
    je whnf_core__proj_kw_miss
    jmp whnf_core__proj
whnf_core__sp_kept:
    retq
whnf_core__app_sl_one:
    addq $1, %rax
    jmp whnf_core__app_k
whnf_core__slow:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rsp, %rbp
    movq $0, 80(%rbp)
    movq %rdx, 0(%rbp)
    movl %esi, %esi
    movq %rsi, 8(%rbp)
    movl %edi, %ebx
    xorl %r12d, %r12d
    jmp whnf_core__loop_t
whnf_core__loop:
    subq $1, 64(%r14)
    jb cl_exhausted
whnf_core__loop_t:
    movzbl (%r15,%rbx,4), %eax
    cmpl $5, %eax
    je whnf_core__app
    cmpl $11, %eax
    je whnf_core__proj
    cmpl $8, %eax
    je whnf_core__let
    cmpl $1, %eax
    je cl_decline
    movl %ebx, %r13d
    jmp whnf_core__finish
whnf_core__app:
    movl %ebx, %edx
    xorl %eax, %eax
whnf_core__app_sl:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne whnf_core__app_sl_one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %rax
    cmpb $5, 0(%r15,%rdx,4)
    je whnf_core__app_sl
whnf_core__app_k:
    movq %rax, 16(%rbp)
    movq %rdx, 32(%rbp)
    movzbl (%r15,%rdx,4), %ecx
    cmpl $6, %ecx
    je whnf_core__ns
    cmpl $11, %ecx
    je whnf_core__ns
    cmpl $4, %ecx
    je whnf_core__app_c
    cmpl $8, %ecx
    je whnf_core__ns
    cmpl $1, %ecx
    je whnf_core__ns
    jmp whnf_core__done_e
whnf_core__app_c:
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je whnf_core__ef_a0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
whnf_core__ef_a_k:
    cmpb $6, 0(%rax)
    jne whnf_core__done_e
    movq 32(%rbp), %rcx
    movl 12(%r15,%rcx,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne whnf_core__done_e
    movl 24(%rax), %esi
    addq $1, %rsi
    cmpq 16(%rbp), %rsi
    ja whnf_core__done_e
    movq %rax, 40(%rbp)
    movq %rdx, 48(%rbp)
    movq %rsi, 56(%rbp)
    movq %rcx, 64(%rbp)
    movq 16(%rbp), %rax
    leaq 15(,%rax,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
whnf_core__buf_stuck:
    subq %rcx, %rsp
    movq %rcx, 24(%rbp)
    movq %rsp, %r13
    movl %ebx, %edi
    movq %r13, %rsi
    movq 16(%rbp), %rdx
whnf_core__wm2f0l:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne whnf_core__wm2f0l
    movq 40(%rbp), %rdi
    movq 48(%rbp), %rsi
    movq 64(%rbp), %rdx
    movq %r13, %rcx
    movq 16(%rbp), %r8
    movq 0(%rbp), %r9
    callq iota_rec
    testq %rax, %rax
    je whnf_core__stuck_none
    movl %eax, %edi
    movq %r13, %rsi
    movq 56(%rbp), %rdx
    movq 16(%rbp), %rcx
    callq mk_app_n
    addq 24(%rbp), %rsp
    movl %eax, %ebx
    jmp whnf_core__loop
whnf_core__stuck_none:
    addq 24(%rbp), %rsp
whnf_core__done_e:
    movl %ebx, %r13d
    jmp whnf_core__finish
whnf_core__ns:
    cmpl $0, 8(%rbp)
    jne whnf_core__ns_go
    movl %ebx, %edi
    cmpb $0, 1240(%r14)
    jne whnf_core__ns_kw_call
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe whnf_core__ns_kw_t2m
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne whnf_core__ns_kw_hit
whnf_core__ns_kw_miss:
    cmpq $0, 536(%r14)
    je whnf_core__ns_go
whnf_core__ns_kw_call:
    callq kr_wcore_get
    testl %eax, %eax
    je whnf_core__ns_go
whnf_core__ns_kw_hit:
    movl %eax, %r13d
    jmp whnf_core__finish
whnf_core__ns_kw_t2m:
    leaq 10240(,%rdi,4), %rax
    andq 1504(%r14), %rax
    movq 1496(%r14), %rcx
whnf_core__ns_kw_probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je whnf_core__ns_kw_t2miss
    cmpl %edi, %edx
    je whnf_core__ns_kw_t2hit
    addq $8, %rax
    testb $127, %al
    jne whnf_core__ns_kw_probe
    callq kr_far_t2m
    jmp whnf_core__ns_kw_probe
whnf_core__ns_kw_t2hit:
    shrq $32, %rdx
    movl %edx, %eax
    testl %eax, %eax
    jne whnf_core__ns_kw_hit
    jmp whnf_core__ns_kw_miss
whnf_core__ns_kw_t2miss:
    xorl %eax, %eax
    jmp whnf_core__ns_kw_miss
whnf_core__ns_go:
    movq 32(%rbp), %rdi
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core__ns_call
    movq 16(%rbp), %rax
    leaq 15(,%rax,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
whnf_core__buf_ns:
    subq %rcx, %rsp
    movq %rcx, 24(%rbp)
    movq %rsp, %r13
    movl %ebx, %ecx
    movq %r13, %rsi
    movq 16(%rbp), %rdx
whnf_core__wm2f1l:
    movl 8(%r15,%rcx,4), %eax
    movl 4(%r15,%rcx,4), %ecx
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne whnf_core__wm2f1l
whnf_core__ns_lam:
    subq $1, 64(%r14)
    jb cl_exhausted
    jmp whnf_core__peel0
whnf_core__ns_call:
    cmpl $0, 8(%rbp)
    jne whnf_core__ns_cc
    cmpb $11, 0(%r15,%rdi,4)
    jne whnf_core__ns_cc
    cmpb $0, 1240(%r14)
    jne whnf_core__ns_cc
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    je whnf_core__ns_cc
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq -8(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    jmp whnf_core__ns_cr
whnf_core__ns_cc:
    movq 8(%rbp), %rsi
    movq 0(%rbp), %rdx
    callq whnf_core
whnf_core__ns_cr:
    cmpl 32(%rbp), %eax
    je whnf_core__same_h
    movl %eax, %edi
    movq %rdi, 32(%rbp)
    movq 16(%rbp), %rax
    leaq 15(,%rax,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
whnf_core__buf_nc:
    subq %rcx, %rsp
    movq %rcx, 24(%rbp)
    movq %rsp, %r13
    movl %ebx, %ecx
    movq %r13, %rsi
    movq 16(%rbp), %rdx
whnf_core__wm2f3l:
    movl 8(%r15,%rcx,4), %eax
    movl 4(%r15,%rcx,4), %ecx
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne whnf_core__wm2f3l
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core__nl
whnf_core__peel0:
    movl 8(%r15,%rdi,4), %edi
    movl $1, %esi
    movq 16(%rbp), %rcx
whnf_core__peel:
    cmpq %rcx, %rsi
    je whnf_core__peel_end
    cmpb $6, (%r15,%rdi,4)
    jne whnf_core__peel_end
whnf_core__peel_l:
    movl 8(%r15,%rdi,4), %edi
    addq $1, %rsi
    cmpq %rcx, %rsi
    je whnf_core__peel_end
    cmpb $6, (%r15,%rdi,4)
    je whnf_core__peel_l
whnf_core__peel_end:
    movq %rsi, 56(%rbp)
    movq %rsi, %rdx
    leaq (%r13,%rsi,4), %rsi
    xorl %ecx, %ecx
    cmpw $0, 2(%r15,%rbx,4)
    jne whnf_core__beta_open
    callq asks_range_c
whnf_core__beta_put:
    movq 56(%rbp), %rdx
    movq 16(%rbp), %rcx
    cmpq %rcx, %rdx
    je whnf_core__peel_done
    movl %eax, %edi
    movq %r13, %rsi
    callq mk_app_n
whnf_core__peel_done:
    addq 24(%rbp), %rsp
    jmp whnf_core__cont_key
whnf_core__beta_open:
    callq asks_range_m
    jmp whnf_core__beta_put
whnf_core__nl:
    callq spine_len
    cmpb $4, (%r15,%rdx,4)
    jne whnf_core__acc
    movq %rax, 56(%rbp)
    movq %rdx, 64(%rbp)
    movl 8(%r15,%rdx,4), %edi
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je whnf_core__ef_b0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
whnf_core__ef_b_k:
    cmpb $6, 0(%rax)
    jne whnf_core__acc
    movq 64(%rbp), %rcx
    movl 12(%r15,%rcx,4), %ecx
    movl 12(%rax), %esi
    movl (%rdx,%rsi,8), %esi
    cmpq %rsi, 8(%r15,%rcx,4)
    jne whnf_core__acc
    movl 24(%rax), %esi
    subq 56(%rbp), %rsi
    jb whnf_core__acc
    cmpq 16(%rbp), %rsi
    jae whnf_core__acc
    movq %rax, 40(%rbp)
    movq %rdx, 48(%rbp)
    movq %rsi, 56(%rbp)
    movq %rcx, 64(%rbp)
    movl 32(%rbp), %edi
    movq %r13, %rsi
    xorl %edx, %edx
    movq 56(%rbp), %rcx
    addq $1, %rcx
    callq mk_app_n
    movq %rax, 32(%rbp)
    movq 40(%rbp), %rax
    movl 24(%rax), %eax
    addq $1, %rax
    leaq 15(,%rax,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    cmpq %r8, %rcx
    ja cl_exhausted
whnf_core__buf_iota:
    subq %rcx, %rsp
    movq %rcx, 72(%rbp)
    movl 32(%rbp), %edi
    movq %rsp, %rsi
    movq 40(%rbp), %rdx
    movl 24(%rdx), %edx
    addq $1, %rdx
    callq spine_fill
    movq 40(%rbp), %rdi
    movq 48(%rbp), %rsi
    movq 64(%rbp), %rdx
    movq %rsp, %rcx
    movl 24(%rdi), %r8d
    addq $1, %r8
    movq 0(%rbp), %r9
    callq iota_rec
    addq 72(%rbp), %rsp
    testq %rax, %rax
    je whnf_core__iota_none
    movl %eax, %edi
    movq %r13, %rsi
    movq 56(%rbp), %rdx
    addq $1, %rdx
    movq 16(%rbp), %rcx
    callq mk_app_n
    addq 24(%rbp), %rsp
    jmp whnf_core__cont_key
whnf_core__iota_none:
    movl 32(%rbp), %edi
    movq %r13, %rsi
    movq 56(%rbp), %rdx
    addq $1, %rdx
    movq 16(%rbp), %rcx
    callq mk_app_n
    addq 24(%rbp), %rsp
    jmp whnf_core__done_key
whnf_core__same_h:
    movl %ebx, %eax
    jmp whnf_core__done_key
whnf_core__acc:
    movl 32(%rbp), %edi
    movq %r13, %rsi
    xorl %edx, %edx
    movq 16(%rbp), %rcx
    callq mk_app_n
    addq 24(%rbp), %rsp
whnf_core__done_key:
    movl %eax, %r13d
    cmpl $0, 8(%rbp)
    jne whnf_core__finish
    cmpl %ebx, %r13d
    je whnf_core__finish
whnf_core__done_push:
    leaq -16(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
whnf_core__push_done:
    subq $16, %rsp
    movl %ebx, (%rsp)
    addq $1, %r12
    jmp whnf_core__finish
whnf_core__cont_key:
    cmpl $0, 8(%rbp)
    jne whnf_core__next_c
    leaq -16(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
whnf_core__push_cont:
    subq $16, %rsp
    movl %ebx, (%rsp)
    addq $1, %r12
whnf_core__next:
    movl %eax, %ebx
    jmp whnf_core__loop
whnf_core__next_c:
    movl %eax, %ebx
    addq $1, 80(%rbp)
    cmpq $4, 80(%rbp)
    jne whnf_core__loop
    movq $0, 80(%rbp)
    cmpw $0, 2(%r15,%rbx,4)
    jne whnf_core__loop
    movq 680(%r14), %rax
    addq $24880, %rax
    cmpq 688(%r14), %rax
    ja whnf_core__loop
    movl %ebx, %edi
    movl %ebx, 3712(%r14)
    leaq 3712(%r14), %rsi
    movl $1, %edx
    movl $1, %ecx
    movq 0(%rbp), %r8
    movq $-1, %r10
    xorl %r11d, %r11d
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp wm_core
whnf_core__proj:
    cmpl $0, 8(%rbp)
    jne whnf_core__proj_go
    movl %ebx, %edi
    cmpb $0, 1240(%r14)
    jne whnf_core__proj_kw_call
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe whnf_core__proj_kw_t2m
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne whnf_core__proj_kw_hit
whnf_core__proj_kw_miss:
    cmpq $0, 536(%r14)
    je whnf_core__proj_go
whnf_core__proj_kw_call:
    callq kr_wcore_get
    testl %eax, %eax
    je whnf_core__proj_go
whnf_core__proj_kw_hit:
    movl %eax, %r13d
    jmp whnf_core__finish
whnf_core__proj_kw_t2m:
    leaq 10240(,%rdi,4), %rax
    andq 1504(%r14), %rax
    movq 1496(%r14), %rcx
whnf_core__proj_kw_probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je whnf_core__proj_kw_t2miss
    cmpl %edi, %edx
    je whnf_core__proj_kw_t2hit
    addq $8, %rax
    testb $127, %al
    jne whnf_core__proj_kw_probe
    callq kr_far_t2m
    jmp whnf_core__proj_kw_probe
whnf_core__proj_kw_t2hit:
    shrq $32, %rdx
    movl %edx, %eax
    testl %eax, %eax
    jne whnf_core__proj_kw_hit
    jmp whnf_core__proj_kw_miss
whnf_core__proj_kw_t2miss:
    xorl %eax, %eax
    jmp whnf_core__proj_kw_miss
whnf_core__proj_go:
    movl 12(%r15,%rbx,4), %edi
    cmpl $0, 8(%rbp)
    jne whnf_core__proj_cheap
    movl 8(%r15,%rbx,4), %esi
    movq 24(%r15,%rbx,4), %rdx
    movq 0(%rbp), %rcx
    callq wm_proj
    testq %rax, %rax
    jne whnf_core__cont_key
    movl 12(%r15,%rbx,4), %edi
    movq 0(%rbp), %rsi
    callq whnf
    jmp whnf_core__proj_c
whnf_core__proj_cheap:
    movl %edi, %ecx
whnf_core__pcs_walk:
    cmpb $5, 0(%r15,%rcx,4)
    jne whnf_core__pcs_head
    movl 4(%r15,%rcx,4), %ecx
    jmp whnf_core__pcs_walk
whnf_core__pcs_head:
    cmpb $4, 0(%r15,%rcx,4)
    jne whnf_core__pcs_try
    movl 8(%r15,%rcx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je whnf_core__pcs_try
    movq 1248(%r14), %r11
    cmpb $5, 0(%r11,%r10,8)
    je whnf_core__pcs_try
    cmpb $6, 0(%r11,%r10,8)
    je whnf_core__pcs_try
    subq $2, 64(%r14)
    jb cl_exhausted
    leaq -8(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    movl %ebx, %r13d
    jmp whnf_core__finish
whnf_core__pcs_try:
    movl $1, %esi
    movq 0(%rbp), %rdx
    callq whnf_core
whnf_core__proj_c:
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movq 0(%rbp), %rcx
    callq reduce_proj
    testq %rax, %rax
    jne whnf_core__cont_key
    movl %ebx, %r13d
    cmpl $0, 8(%rbp)
    jne whnf_core__finish
    jmp whnf_core__done_push
whnf_core__let:
    cmpl $0, 8(%rbp)
    jne whnf_core__let_go
    movl %ebx, %edi
    callq kr_wcore_get
    testl %eax, %eax
    je whnf_core__let_go
    movl %eax, %r13d
    jmp whnf_core__finish
whnf_core__let_go:
    movl 24(%r15,%rbx,4), %edi
    movl 12(%r15,%rbx,4), %esi
    xorl %edx, %edx
    callq asks_inst1_m
    jmp whnf_core__cont_key
whnf_core__finish:
    testq %r12, %r12
    je whnf_core__ret
whnf_core__store:
    movl (%rsp), %edi
    movl %r13d, %esi
    callq kr_wcore_put
    addq $16, %rsp
    subq $1, %r12
    jne whnf_core__store
whnf_core__ret:
    movl %r13d, %eax
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
whnf_core__ef_a0:
    callq env_find
    testq %rax, %rax
    je whnf_core__done_e
    jmp whnf_core__ef_a_k
whnf_core__ef_b0:
    callq env_find
    testq %rax, %rax
    je whnf_core__acc
    jmp whnf_core__ef_b_k
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
    retq
.size whnf_core, .-whnf_core
