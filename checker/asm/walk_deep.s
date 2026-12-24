# @function wk_entry wk_walk_n wk_walk_l inst_rev_go_d inst_lr_go_d wk_point wk_ask
.text
.globl wk_entry
.type wk_entry, @function
wk_entry:
    subq $8, %rsp
    callq entry_layout_x
    addq $8, %rsp
    movq 1216(%r14), %rcx
    subq $16777216, %rcx
    movq %rcx, 96(%r14)
    movabsq $9223372036586340352, %rcx
    movq %rcx, 3976(%r14)
    cmpq $0, 2184(%r14)
    jne wk_entry__small
    movq $1, 96(%r14)
    movq $0, 3976(%r14)
wk_entry__small:
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
.size wk_entry, .-wk_entry
.globl wk_walk_n
.type wk_walk_n, @function
wk_walk_n:
    movq 96(%r14), %rcx
    cmpq 56(%r14), %rcx
    jb inst_rev_was_n
    movq %rsp, 3920(%r14)
    movl %ebp, 3928(%r14)
    movl %edi, 4016(%r14)
    movq %rbx, 3992(%r14)
    movq %r12, 4008(%r14)
    jmp inst_rev_go_n
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
.size wk_walk_n, .-wk_walk_n
.globl wk_walk_l
.type wk_walk_l, @function
wk_walk_l:
    movq 96(%r14), %rcx
    cmpq 56(%r14), %rcx
    jb inst_lr_was
    movq %rsp, 3920(%r14)
    movl $-1, 3928(%r14)
    jmp inst_lr_go
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
.size wk_walk_l, .-wk_walk_l
.globl inst_rev_go_d
.type inst_rev_go_d, @function
inst_rev_go_d:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 3640(%r14), %esi
    cmpl 3896(%r14), %esi
    je inst_rev_go_d__ask
    movl %esi, 3896(%r14)
    addl $1, 3904(%r14)
inst_rev_go_d__ask:
    callq wk_ask
    testl %eax, %eax
    je inst_rev_go_d__visit
    retq
inst_rev_go_d__visit:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_d__notapp
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__app_fc
    callq inst_rev_go_n
inst_rev_go_d__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_d__app_av
    callq inst_rev_go_n
inst_rev_go_d__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_d__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_d__nbeh
inst_rev_go_d__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_d__out
    callq st_mk_app_swk
inst_rev_go_d__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_rev_go_d__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_d__nbeho
inst_rev_go_d__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_d__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_rev_go_d__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_d__ntab
    jmp inst_rev_go_d__nbehk
inst_rev_go_d__nnew:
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
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_rev_go_d__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_d__app_av
    callq inst_rev_go_n
    jmp inst_rev_go_d__app_a
inst_rev_go_d__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_d__app_a
inst_rev_go_d__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_rev_go_d__app_a
inst_rev_go_d__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_go_d__bin
    cmpb $7, %al
    je inst_rev_go_d__bin
    cmpb $1, %al
    je inst_rev_go_d__bvar
    cmpb $8, %al
    je inst_rev_go_d__let
    cmpb $11, %al
    je inst_rev_go_d__proj
    movl %edi, %eax
    retq
inst_rev_go_d__bvar:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    retq
inst_rev_go_d__bin:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_d__bin_tv
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_d__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_d__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_d__bin_bv
    addq 3648(%r14), %r13
    callq inst_rev_go_n
inst_rev_go_d__bin_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_d__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_d__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_d__out3
inst_rev_go_d__bin_pi:
    callq st_mk_pi
inst_rev_go_d__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_go_d__out
inst_rev_go_d__bin_tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_d__bin_tw:
    movl %eax, %edi
    jmp inst_rev_go_d__bin_t
inst_rev_go_d__bin_bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_d__bin_bw:
    movl %eax, %edi
    jmp inst_rev_go_d__bin_b
inst_rev_go_d__let:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__let_t
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_d__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__let_v
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_d__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_d__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_d__let_b
    addq 3648(%r14), %r13
    callq inst_rev_go_n
inst_rev_go_d__let_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_d__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_d__out3
inst_rev_go_d__proj:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_go_n
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_go_d__out3
inst_rev_go_d__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_d__bin_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_d__bin_z
inst_rev_go_d__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_d__let_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_d__let_z
.size inst_rev_go_d, .-inst_rev_go_d
.globl inst_lr_go_d
.type inst_lr_go_d, @function
inst_lr_go_d:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 3640(%r14), %esi
    cmpl 3896(%r14), %esi
    je inst_lr_go_d__ask
    movl %esi, 3896(%r14)
    addl $1, 3904(%r14)
inst_lr_go_d__ask:
    callq wk_ask
    testl %eax, %eax
    je inst_lr_go_d__visit
    retq
inst_lr_go_d__visit:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, (%r15,%rdi,4)
    jne inst_lr_go_d__notapp
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__fl
    callq inst_lr_go
inst_lr_go_d__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__an
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__al
    callq inst_lr_go
inst_lr_go_d__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_go_d__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_d__nbeh
inst_lr_go_d__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_go_d__out
    callq st_mk_app_swk
inst_lr_go_d__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_lr_go_d__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__fr
inst_lr_go_d__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__fw
inst_lr_go_d__fr:
    callq inst_rev_go_n
    jmp inst_lr_go_d__fw
inst_lr_go_d__fs:
    movl %edi, %eax
    jmp inst_lr_go_d__fw
inst_lr_go_d__fl:
    callq inst_lr_lc
    jmp inst_lr_go_d__fw
inst_lr_go_d__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__ar
inst_lr_go_d__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__app
inst_lr_go_d__ar:
    callq inst_rev_go_n
    jmp inst_lr_go_d__app
inst_lr_go_d__as:
    movl %edi, %eax
    jmp inst_lr_go_d__app
inst_lr_go_d__al:
    callq inst_lr_lc
    jmp inst_lr_go_d__app
inst_lr_go_d__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_go_d__nbeho
inst_lr_go_d__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_go_d__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_lr_go_d__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_go_d__ntab
    jmp inst_lr_go_d__nbehk
inst_lr_go_d__nnew:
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
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    jmp wk_point
inst_lr_go_d__notapp:
    subq $16, %rsp
    movzbl (%r15,%rbx,4), %eax
    cmpl $11, %eax
    je inst_lr_go_d__proj
    cmpq $65534, %rbp
    jae cl_exhausted
    cmpl $8, %eax
    je inst_lr_go_d__let
    movl 4(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__tn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__tl
    callq inst_lr_go
inst_lr_go_d__tw:
    movl %eax, 0(%rsp)
    movl 8(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__bl
    callq inst_lr_go
inst_lr_go_d__bw:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl %eax, %esi
    cmpb $6, (%r15,%rbx,4)
    jne inst_lr_go_d__pi
    callq st_mk_lam
    addq $16, %rsp
    jmp inst_lr_go_d__out
inst_lr_go_d__pi:
    callq st_mk_pi
    addq $16, %rsp
    jmp inst_lr_go_d__out
inst_lr_go_d__tn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__ts
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__tr
inst_lr_go_d__tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__tw
inst_lr_go_d__tr:
    callq inst_rev_go_n
    jmp inst_lr_go_d__tw
inst_lr_go_d__ts:
    movl %edi, %eax
    jmp inst_lr_go_d__tw
inst_lr_go_d__tl:
    callq inst_lr_lc
    jmp inst_lr_go_d__tw
inst_lr_go_d__bn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__bs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__br
inst_lr_go_d__bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__bw
inst_lr_go_d__br:
    callq inst_rev_go_n
    jmp inst_lr_go_d__bw
inst_lr_go_d__bs:
    movl %edi, %eax
    jmp inst_lr_go_d__bw
inst_lr_go_d__bl:
    callq inst_lr_lc
    jmp inst_lr_go_d__bw
inst_lr_go_d__proj:
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__xn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__xl
    callq inst_lr_go
inst_lr_go_d__xw:
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    addq $16, %rsp
    jmp inst_lr_go_d__out
inst_lr_go_d__xn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__xs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__xr
inst_lr_go_d__xv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__xw
inst_lr_go_d__xr:
    callq inst_rev_go_n
    jmp inst_lr_go_d__xw
inst_lr_go_d__xs:
    movl %edi, %eax
    jmp inst_lr_go_d__xw
inst_lr_go_d__xl:
    callq inst_lr_lc
    jmp inst_lr_go_d__xw
inst_lr_go_d__let:
    movl 8(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__un
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__ul
    callq inst_lr_go
inst_lr_go_d__uw:
    movl %eax, 0(%rsp)
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__vn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__vl
    callq inst_lr_go
inst_lr_go_d__vw:
    movl %eax, 4(%rsp)
    movl 24(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_go_d__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__wl
    callq inst_lr_go
inst_lr_go_d__ww:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, %edx
    callq st_mk_let
    addq $16, %rsp
    jmp inst_lr_go_d__out
inst_lr_go_d__un:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__us
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__ur
inst_lr_go_d__uv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__uw
inst_lr_go_d__ur:
    callq inst_rev_go_n
    jmp inst_lr_go_d__uw
inst_lr_go_d__us:
    movl %edi, %eax
    jmp inst_lr_go_d__uw
inst_lr_go_d__ul:
    callq inst_lr_lc
    jmp inst_lr_go_d__uw
inst_lr_go_d__vn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__vs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__vr
inst_lr_go_d__vv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__vw
inst_lr_go_d__vr:
    callq inst_rev_go_n
    jmp inst_lr_go_d__vw
inst_lr_go_d__vs:
    movl %edi, %eax
    jmp inst_lr_go_d__vw
inst_lr_go_d__vl:
    callq inst_lr_lc
    jmp inst_lr_go_d__vw
inst_lr_go_d__wn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_go_d__ws
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_go_d__wr
inst_lr_go_d__wv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_go_d__ww
inst_lr_go_d__wr:
    callq inst_rev_go_n
    jmp inst_lr_go_d__ww
inst_lr_go_d__ws:
    movl %edi, %eax
    jmp inst_lr_go_d__ww
inst_lr_go_d__wl:
    callq inst_lr_lc
    jmp inst_lr_go_d__ww
.size inst_lr_go_d, .-inst_lr_go_d
.globl wk_point
.type wk_point, @function
wk_point:
    movq %rsp, %r8
    testl $1920, %r8d
    je wk_point__keep
    retq
wk_point__keep:
    pushq %rax
    movl $1, %ecx
    callq wk_look
    testl %eax, %eax
    jne wk_point__have
    cmpq $1, %rcx
    je wk_point__have
    popq %rax
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
wk_point__have:
    popq %rax
    retq
.size wk_point, .-wk_point
.globl wk_ask
.type wk_ask, @function
wk_ask:
    movabsq $-2960836687050146413, %r8
    imulq %rdx, %r8
    movl 3900(%r14), %r10d
    pushq %rcx
    pushq %rdi
    movabsq $7248805888, %r11
    addq %r14, %r11
    movq %r8, %rdi
    shrq $48, %rdi
    leaq -134744064(%r11,%rdi,8), %rdi
    movl $46, %ecx
    movl 3904(%r14), %esi
    cmpl %esi, 4(%rdi)
    jne wk_ask__none
wk_ask__at:
    movl (%rdi), %eax
    andl $8388607, %eax
    je wk_ask__none
    shlq $4, %rax
    cmpq %rdx, (%r11,%rax)
    jne wk_ask__down
    cmpl %r10d, 12(%r11,%rax)
    je wk_ask__found
wk_ask__down:
    testl %ecx, %ecx
    js wk_ask__none
    movq %r8, %r9
    shrq %cl, %r9
    andl $3, %r9d
    leaq (%rax,%r9,4), %r9
    leaq -134219776(%r11,%r9), %rdi
    subl $2, %ecx
    jmp wk_ask__at
wk_ask__found:
    movl 8(%r11,%rax), %eax
    popq %rdi
    popq %rcx
    retq
wk_ask__none:
    popq %rdi
    popq %rcx
    xorl %eax, %eax
    retq
.size wk_ask, .-wk_ask
