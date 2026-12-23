# @function inst_lr inst_lr_lc inst_lr_go
.text
.globl inst_lr
.type inst_lr, @function
inst_lr:
    testl $512, (%r15,%rdi,4)
    je inst_lr__rev
    cmpw $0, 2(%r15,%rdi,4)
    je inst_lr__lv
    movl 8(%r15,%rcx,4), %eax
    movl 16(%r15,%rax,4), %eax
    movq 1248(%r14), %r8
    leaq (%r8,%rax,8), %r9
    movl 12(%r9), %eax
    movl (%r8,%rax,8), %r10d
    leaq 4(%r8,%rax,8), %r9
    movl 12(%r15,%rcx,4), %eax
    leaq 16(%r15,%rax,4), %r11
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $136, %rsp
    movq %rdi, 32(%rsp)
    movq %rsi, 40(%rsp)
    movq %rdx, 48(%rsp)
    movq %rcx, 56(%rsp)
    cmpq $0, 536(%r14)
    jne inst_lr__two
    cmpq $65535, %rdx
    ja inst_lr__two
    testl %r10d, %r10d
    je inst_lr__two
    movq %r11, 8(%rsp)
    cmpq $11, %rdx
    ja inst_lr__nokeep
    movq $0, 80(%rsp)
    movq $0, 88(%rsp)
    movq $0, 96(%rsp)
    movq $0, 104(%rsp)
    movq $0, 112(%rsp)
    movq $0, 120(%rsp)
    movl %ecx, 80(%rsp)
    movq %rdx, %r8
    negq %r8
inst_lr__cp:
    movl (%rsi,%r8,4), %eax
    movl %eax, 128(%rsp,%r8,4)
    addq $1, %r8
    jne inst_lr__cp
    leaq 8388608(%rdx), %r13
    shlq $32, %r13
    orq %rdi, %r13
    movq %r13, 72(%rsp)
    imulq $1821285621, %r13, %r12
    addq 120(%rsp), %r12
    imulq $1821285621, %r12, %r12
    addq 112(%rsp), %r12
    imulq $1821285621, %r12, %r12
    addq 104(%rsp), %r12
    addq 80(%rsp), %r12
    imulq $-1640531535, %r12, %r12
    shrq $32, %r12
    andq 3600(%r14), %r12
    addq 3608(%r14), %r12
    movq %r12, 64(%rsp)
    cmpq %r13, (%r12)
    jne inst_lr__miss
    movq 120(%rsp), %rax
    cmpq %rax, 8(%r12)
    jne inst_lr__miss
    movq 112(%rsp), %rax
    cmpq %rax, 16(%r12)
    jne inst_lr__miss
    movq 104(%rsp), %rax
    cmpq %rax, 24(%r12)
    jne inst_lr__miss
    movq 96(%rsp), %rax
    cmpq %rax, 40(%r12)
    jne inst_lr__miss
    movq 88(%rsp), %rax
    cmpq %rax, 48(%r12)
    jne inst_lr__miss
    movq 80(%rsp), %rax
    cmpq %rax, 56(%r12)
    jne inst_lr__miss
    movl 32(%r12), %eax
    jmp inst_lr__out
inst_lr__nokeep:
    movq $0, 64(%rsp)
inst_lr__miss:
    xorl %r8d, %r8d
inst_lr__idl:
    movl (%r11,%r8,4), %ecx
    cmpb $20, (%r15,%rcx,4)
    jne inst_lr__names
    movl 8(%r15,%rcx,4), %ecx
    cmpl (%r9,%r8,4), %ecx
    jne inst_lr__names
    addq $1, %r8
    cmpq %r10, %r8
    jb inst_lr__idl
    addq $136, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
inst_lr__rev:
    xorl %ecx, %ecx
    jmp inst_rev_range_m
inst_lr__lv:
    movq %rcx, %rsi
    jmp wm_lv
inst_lr__names:
    movl %r10d, %r8d
    movabsq $11400714819323198485, %rdx
    xorl %ecx, %ecx
inst_lr__nh:
    movl (%r9,%rcx,4), %eax
    addq %rax, %r8
    imulq %rdx, %r8
    addq $1, %rcx
    cmpq %r10, %rcx
    jb inst_lr__nh
    shrq $46, %r8
    andq $262140, %r8
    movq 3632(%r14), %rbx
    addq $16777216, %rbx
    movl 8(%rbx,%r8), %eax
    testl %eax, %eax
    je inst_lr__nopool
    cmpl %r10d, (%rbx,%rax)
    jne inst_lr__nopool
    leaq 4(%rbx,%rax), %rbx
    xorl %ecx, %ecx
inst_lr__npc:
    movl (%rbx,%rcx,4), %eax
    cmpl (%r9,%rcx,4), %eax
    jne inst_lr__nopool
    addq $1, %rcx
    cmpq %r10, %rcx
    jb inst_lr__npc
inst_lr__pin:
    movq %rbx, 0(%rsp)
    movq 56(%rsp), %rax
    movq %rax, 24(%rsp)
    subq %r15, %r11
    subq $16, %r11
    shrq $2, %r11
    shlq $32, %r11
    orq %r10, %r11
    movq %r11, 16(%rsp)
    movq 48(%rsp), %rdx
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    shlq $48, %rdx
    movq %rdx, 3840(%r14)
    xorl %ebp, %ebp
    movq %rsp, %r12
    addl $1, 532(%r14)
    jae inst_lr__gen
    callq walk_wrap
inst_lr__gen:
    movl 532(%r14), %r13d
    callq inst_lr_go
    movq 64(%rsp), %rcx
    testq %rcx, %rcx
    je inst_lr__out
    movq 72(%rsp), %rdx
    movq %rdx, (%rcx)
    movq 120(%rsp), %rdx
    movq %rdx, 8(%rcx)
    movq 112(%rsp), %rdx
    movq %rdx, 16(%rcx)
    movq 104(%rsp), %rdx
    movq %rdx, 24(%rcx)
    movq 96(%rsp), %rdx
    movq %rdx, 40(%rcx)
    movq 88(%rsp), %rdx
    movq %rdx, 48(%rcx)
    movq 80(%rsp), %rdx
    movq %rdx, 56(%rcx)
    movl %eax, %eax
    movq %rax, 32(%rcx)
inst_lr__out:
    addq $136, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
inst_lr__nopool:
    xorl %ebx, %ebx
    jmp inst_lr__pin
inst_lr__two:
    movq 32(%rsp), %rdi
    movq 56(%rsp), %rsi
    callq wm_lv
    movl %eax, %edi
    movq 40(%rsp), %rsi
    movq 48(%rsp), %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_m
    jmp inst_lr__out
.size inst_lr, .-inst_lr
.globl inst_lr_lc
.type inst_lr_lc, @function
inst_lr_lc:
    cmpq $0, 0(%r12)
    je inst_lr_lc__new
    movq 16(%r12), %rdx
    xorq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $32, %rcx
    andq $16777200, %rcx
    addq 3632(%r14), %rcx
    cmpq %rdx, 0(%rcx)
    jne inst_lr_lc__gx
    movl 0(%r12), %eax
    cmpl %eax, 8(%rcx)
    jne inst_lr_lc__gx
    movl 12(%rcx), %eax
    retq
inst_lr_lc__new:
    movq 24(%r12), %rsi
    subq $8, %rsp
    callq wm_lv
    addq $8, %rsp
    movl 532(%r14), %r13d
    retq
inst_lr_lc__gx:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq 0(%r12), %rbx
    movq 8(%r12), %rbp
    movq 16(%r12), %r12
    callq inst_lparams_gx
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size inst_lr_lc, .-inst_lr_lc
.globl inst_lr_go
.type inst_lr_go, @function
inst_lr_go:
    movq 3840(%r14), %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 0(%rcx)
    jne inst_lr_go__miss
    cmpl %r13d, 8(%rcx)
    jne inst_lr_go__miss
    movl 12(%rcx), %eax
    retq
inst_lr_go__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, (%r15,%rdi,4)
    jne inst_lr_go__notapp
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__fl
    callq inst_lr_go
inst_lr_go__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__an
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__al
    callq inst_lr_go
inst_lr_go__app:
    movl %eax, %ecx
    cmpl %ebx, %ecx
    cmovbl %ebx, %ecx
    shlq $32, %rax
    leaq (%rax,%rbx), %r9
    leaq 3(%rcx), %rcx
    cmpq 72(%r14), %rcx
    je inst_lr_go__nnew
    cmpq %r9, 4(%r15,%rcx,4)
    je inst_lr_go__nbeh
inst_lr_go__ntab:
    movabsq $11400714819323198485, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go__out
    callq st_mk_app_swk
inst_lr_go__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl %r13d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_lr_go__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__fr
inst_lr_go__fv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__fr
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__fw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__fw
inst_lr_go__fr:
    callq inst_rev_go_m
    jmp inst_lr_go__fw
inst_lr_go__fs:
    movl %edi, %eax
    jmp inst_lr_go__fw
inst_lr_go__fl:
    callq inst_lr_lc
    jmp inst_lr_go__fw
inst_lr_go__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__ar
inst_lr_go__av:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__ar
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__app
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__app
inst_lr_go__ar:
    callq inst_rev_go_m
    jmp inst_lr_go__app
inst_lr_go__as:
    movl %edi, %eax
    jmp inst_lr_go__app
inst_lr_go__al:
    callq inst_lr_lc
    jmp inst_lr_go__app
inst_lr_go__nbeh:
    movzbl -12(%r15,%rcx,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    ja inst_lr_go__ntab
    cmpb $5, (%r15,%rcx,4)
    jne inst_lr_go__ntab
    movl %ecx, %eax
    jmp inst_lr_go__out
inst_lr_go__nnew:
    callq st_mk_app_new
    jmp inst_lr_go__out
inst_lr_go__notapp:
    subq $16, %rsp
    movzbl (%r15,%rbx,4), %eax
    cmpl $11, %eax
    je inst_lr_go__proj
    cmpq $65534, %rbp
    jae inst_lr_go__edge
    cmpl $8, %eax
    je inst_lr_go__let
    movl 4(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__tn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__tl
    callq inst_lr_go
inst_lr_go__tw:
    movl %eax, 0(%rsp)
    movl 8(%r15,%rbx,4), %edi
    addq $1, %rbp
    addl $1, 3844(%r14)
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__bl
    callq inst_lr_go
inst_lr_go__bw:
    subl $1, 3844(%r14)
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl %eax, %esi
    cmpb $6, (%r15,%rbx,4)
    jne inst_lr_go__pi
    callq st_mk_lam
    addq $16, %rsp
    jmp inst_lr_go__out
inst_lr_go__pi:
    callq st_mk_pi
    addq $16, %rsp
    jmp inst_lr_go__out
inst_lr_go__tn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__ts
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__tr
inst_lr_go__tv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__tr
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__tw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__tw
inst_lr_go__tr:
    callq inst_rev_go_m
    jmp inst_lr_go__tw
inst_lr_go__ts:
    movl %edi, %eax
    jmp inst_lr_go__tw
inst_lr_go__tl:
    callq inst_lr_lc
    jmp inst_lr_go__tw
inst_lr_go__bn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__bs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__br
inst_lr_go__bv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__br
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__bw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__bw
inst_lr_go__br:
    callq inst_rev_go_m
    jmp inst_lr_go__bw
inst_lr_go__bs:
    movl %edi, %eax
    jmp inst_lr_go__bw
inst_lr_go__bl:
    callq inst_lr_lc
    jmp inst_lr_go__bw
inst_lr_go__proj:
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__xn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__xl
    callq inst_lr_go
inst_lr_go__xw:
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    addq $16, %rsp
    jmp inst_lr_go__out
inst_lr_go__xn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__xs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__xr
inst_lr_go__xv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__xr
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__xw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__xw
inst_lr_go__xr:
    callq inst_rev_go_m
    jmp inst_lr_go__xw
inst_lr_go__xs:
    movl %edi, %eax
    jmp inst_lr_go__xw
inst_lr_go__xl:
    callq inst_lr_lc
    jmp inst_lr_go__xw
inst_lr_go__let:
    movl 8(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__un
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__ul
    callq inst_lr_go
inst_lr_go__uw:
    movl %eax, 0(%rsp)
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__vn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__vl
    callq inst_lr_go
inst_lr_go__vw:
    movl %eax, 4(%rsp)
    movl 24(%r15,%rbx,4), %edi
    addq $1, %rbp
    addl $1, 3844(%r14)
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__wl
    callq inst_lr_go
inst_lr_go__ww:
    subl $1, 3844(%r14)
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, %edx
    callq st_mk_let
    addq $16, %rsp
    jmp inst_lr_go__out
inst_lr_go__un:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__us
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__ur
inst_lr_go__uv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__ur
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__uw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__uw
inst_lr_go__ur:
    callq inst_rev_go_m
    jmp inst_lr_go__uw
inst_lr_go__us:
    movl %edi, %eax
    jmp inst_lr_go__uw
inst_lr_go__ul:
    callq inst_lr_lc
    jmp inst_lr_go__uw
inst_lr_go__vn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__vs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__vr
inst_lr_go__vv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__vr
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__vw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__vw
inst_lr_go__vr:
    callq inst_rev_go_m
    jmp inst_lr_go__vw
inst_lr_go__vs:
    movl %edi, %eax
    jmp inst_lr_go__vw
inst_lr_go__vl:
    callq inst_lr_lc
    jmp inst_lr_go__vw
inst_lr_go__wn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__ws
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__wr
inst_lr_go__wv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_lr_go__wr
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_lr_go__ww
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_lr_go__ww
inst_lr_go__wr:
    callq inst_rev_go_m
    jmp inst_lr_go__ww
inst_lr_go__ws:
    movl %edi, %eax
    jmp inst_lr_go__ww
inst_lr_go__wl:
    callq inst_lr_lc
    jmp inst_lr_go__ww
inst_lr_go__edge:
    jmp cl_exhausted
.size inst_lr_go, .-inst_lr_go
