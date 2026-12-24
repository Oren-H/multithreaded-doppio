# @function inst_lr inst_lr_lc inst_lr_go inst_lr_go_b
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
    cmpq $65534, %rdx
    ja inst_lr__two
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq %rdx, %r8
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
    jmp inst_rev_range_c
inst_lr__lv:
    movq %rcx, %rsi
    jmp wm_lv
inst_lr__names:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq 56(%rsp), %rax
    movl 8(%r15,%rax,4), %eax
    leal (%rax,%rax), %ecx
    andl $65520, %ecx
    movq 335478792(%r14,%rcx), %rbx
    cmpq %rax, 335478784(%r14,%rcx)
    jne inst_lr__npold
    cmpl %r10d, -4(%rbx)
    je inst_lr__pin
inst_lr__npold:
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
    movq 56(%rsp), %rax
    movl 8(%r15,%rax,4), %eax
    leal (%rax,%rax), %ecx
    andl $65520, %ecx
    movq %rax, 335478784(%r14,%rcx)
    movq %rbx, 335478792(%r14,%rcx)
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
    xorl %ebp, %ebp
    movq %rsp, %r12
    addl $65536, 3640(%r14)
    jae inst_lr__num
    callq inst_rev_n_clear
inst_lr__num:
    movl 3640(%r14), %r13d
    shlq $32, %r13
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
    callq inst_rev_range_c
    jmp inst_lr__out
.size inst_lr, .-inst_lr
.globl inst_lr_lc
.type inst_lr_lc, @function
inst_lr_lc:
    cmpq $0, 0(%r12)
    je inst_lr_lc__new
    movq 16(%r12), %rdx
    xorq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $20, %rcx
    andl $16777200, %ecx
    cmpq %rdx, 301989888(%r14,%rcx)
    jne inst_lr_lc__gx
    movl 0(%r12), %eax
    cmpl %eax, 301989896(%r14,%rcx)
    jne inst_lr_lc__gx
    movl 301989900(%r14,%rcx), %eax
    retq
inst_lr_lc__new:
    movq 24(%r12), %rsi
    subq $8, %rsp
    callq wm_lv
    addq $8, %rsp
    movl $0, 3644(%r14)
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
    leaq (%r13,%rdi), %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $26, %rcx
    andl $2097136, %ecx
    cmpq %rdx, 278921216(%r14,%rcx)
    jne inst_lr_go__miss
    movl 278921224(%r14,%rcx), %eax
    retq
inst_lr_go__miss:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_lr_go_b__miss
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
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_go__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go__nbeh
inst_lr_go__ntab:
    movabsq $21474836484, %rax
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
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
inst_lr_go__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go__fr
inst_lr_go__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__fw
inst_lr_go__fr:
    callq inst_rev_go_n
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__app
inst_lr_go__ar:
    callq inst_rev_go_n
    jmp inst_lr_go__app
inst_lr_go__as:
    movl %edi, %eax
    jmp inst_lr_go__app
inst_lr_go__al:
    callq inst_lr_lc
    jmp inst_lr_go__app
inst_lr_go__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_go__nbeho
inst_lr_go__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_go__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
    retq
inst_lr_go__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_go__ntab
    jmp inst_lr_go__nbehk
inst_lr_go__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
    retq
    retq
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
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__bl
    callq inst_lr_go
inst_lr_go__bw:
    subq 3648(%r14), %r13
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__tw
inst_lr_go__tr:
    callq inst_rev_go_n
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__bw
inst_lr_go__br:
    callq inst_rev_go_n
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__xw
inst_lr_go__xr:
    callq inst_rev_go_n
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
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go__wl
    callq inst_lr_go
inst_lr_go__ww:
    subq 3648(%r14), %r13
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__uw
inst_lr_go__ur:
    callq inst_rev_go_n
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__vw
inst_lr_go__vr:
    callq inst_rev_go_n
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
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go__ww
inst_lr_go__wr:
    callq inst_rev_go_n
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
.globl inst_lr_go_b
.type inst_lr_go_b, @function
inst_lr_go_b:
    leaq (%r13,%rdi), %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $26, %rcx
    andl $2097136, %ecx
    cmpq %rdx, 278921216(%r14,%rcx)
    jne inst_lr_go_b__miss
    movl 278921224(%r14,%rcx), %eax
    retq
inst_lr_go_b__miss:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, (%r15,%rdi,4)
    jne inst_lr_go_b__notapp
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__fl
    callq inst_lr_go_b
inst_lr_go_b__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    jne inst_lr_go_b__ap
inst_lr_go_b__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__ar
inst_lr_go_b__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_lr_go_b__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_go_b__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_b__nbeh
inst_lr_go_b__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_b__out
    callq st_mk_app_swk
inst_lr_go_b__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
inst_lr_go_b__ar:
    callq inst_rev_go_b
    jmp inst_lr_go_b__app
inst_lr_go_b__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__fr
inst_lr_go_b__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__fw
inst_lr_go_b__fr:
    callq inst_rev_go_b
    jmp inst_lr_go_b__fw
inst_lr_go_b__fs:
    movl %edi, %eax
    jmp inst_lr_go_b__fw
inst_lr_go_b__fl:
    callq inst_lr_lc
    jmp inst_lr_go_b__fw
inst_lr_go_b__ap:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__al
    callq inst_lr_go_b
    jmp inst_lr_go_b__app
inst_lr_go_b__as:
    movl %edi, %eax
    jmp inst_lr_go_b__app
inst_lr_go_b__al:
    callq inst_lr_lc
    jmp inst_lr_go_b__app
inst_lr_go_b__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_go_b__nbeho
inst_lr_go_b__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_go_b__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
    retq
inst_lr_go_b__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_go_b__ntab
    jmp inst_lr_go_b__nbehk
inst_lr_go_b__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $30, %rcx
    movl 0(%r15,%rcx,4), %r10d
    movl %esi, %edx
    orl %r10d, %edx
    andl $3840, %edx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rdx,%rsi), %edx
    movw %dx, %r11w
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx)
    movl %eax, 278921224(%r14,%rcx)
    retq
    retq
    retq
inst_lr_go_b__notapp:
    subq $16, %rsp
    movzbl (%r15,%rbx,4), %eax
    cmpl $11, %eax
    je inst_lr_go_b__proj
    cmpq $65534, %rbp
    jae inst_lr_go_b__edge
    cmpl $8, %eax
    je inst_lr_go_b__let
    movl 4(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__tn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__tl
    callq inst_lr_go_b
inst_lr_go_b__tw:
    movl %eax, 0(%rsp)
    movl 8(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__bl
    callq inst_lr_go_b
inst_lr_go_b__bw:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl %eax, %esi
    cmpb $6, (%r15,%rbx,4)
    jne inst_lr_go_b__pi
    callq st_mk_lam
    addq $16, %rsp
    jmp inst_lr_go_b__out
inst_lr_go_b__pi:
    callq st_mk_pi
    addq $16, %rsp
    jmp inst_lr_go_b__out
inst_lr_go_b__tn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__ts
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__tr
inst_lr_go_b__tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__tw
inst_lr_go_b__tr:
    callq inst_rev_go_b
    jmp inst_lr_go_b__tw
inst_lr_go_b__ts:
    movl %edi, %eax
    jmp inst_lr_go_b__tw
inst_lr_go_b__tl:
    callq inst_lr_lc
    jmp inst_lr_go_b__tw
inst_lr_go_b__bn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__bs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__br
inst_lr_go_b__bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__bw
inst_lr_go_b__br:
    callq inst_rev_go_b
    jmp inst_lr_go_b__bw
inst_lr_go_b__bs:
    movl %edi, %eax
    jmp inst_lr_go_b__bw
inst_lr_go_b__bl:
    callq inst_lr_lc
    jmp inst_lr_go_b__bw
inst_lr_go_b__proj:
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__xn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__xl
    callq inst_lr_go_b
inst_lr_go_b__xw:
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    addq $16, %rsp
    jmp inst_lr_go_b__out
inst_lr_go_b__xn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__xs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__xr
inst_lr_go_b__xv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__xw
inst_lr_go_b__xr:
    callq inst_rev_go_b
    jmp inst_lr_go_b__xw
inst_lr_go_b__xs:
    movl %edi, %eax
    jmp inst_lr_go_b__xw
inst_lr_go_b__xl:
    callq inst_lr_lc
    jmp inst_lr_go_b__xw
inst_lr_go_b__let:
    movl 8(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__un
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__ul
    callq inst_lr_go_b
inst_lr_go_b__uw:
    movl %eax, 0(%rsp)
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__vn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__vl
    callq inst_lr_go_b
inst_lr_go_b__vw:
    movl %eax, 4(%rsp)
    movl 24(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_b__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__wl
    callq inst_lr_go_b
inst_lr_go_b__ww:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, %edx
    callq st_mk_let
    addq $16, %rsp
    jmp inst_lr_go_b__out
inst_lr_go_b__un:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__us
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__ur
inst_lr_go_b__uv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__uw
inst_lr_go_b__ur:
    callq inst_rev_go_b
    jmp inst_lr_go_b__uw
inst_lr_go_b__us:
    movl %edi, %eax
    jmp inst_lr_go_b__uw
inst_lr_go_b__ul:
    callq inst_lr_lc
    jmp inst_lr_go_b__uw
inst_lr_go_b__vn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__vs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__vr
inst_lr_go_b__vv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__vw
inst_lr_go_b__vr:
    callq inst_rev_go_b
    jmp inst_lr_go_b__vw
inst_lr_go_b__vs:
    movl %edi, %eax
    jmp inst_lr_go_b__vw
inst_lr_go_b__vl:
    callq inst_lr_lc
    jmp inst_lr_go_b__vw
inst_lr_go_b__wn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_b__ws
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_b__wr
inst_lr_go_b__wv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_b__ww
inst_lr_go_b__wr:
    callq inst_rev_go_b
    jmp inst_lr_go_b__ww
inst_lr_go_b__ws:
    movl %edi, %eax
    jmp inst_lr_go_b__ww
inst_lr_go_b__wl:
    callq inst_lr_lc
    jmp inst_lr_go_b__ww
inst_lr_go_b__edge:
    jmp cl_exhausted
    retq
    retq
    retq
.size inst_lr_go_b, .-inst_lr_go_b
