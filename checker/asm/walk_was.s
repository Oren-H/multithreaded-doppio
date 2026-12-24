# @function inst_rev_was_n inst_rev_was_b inst_lr_was inst_lr_was_b ctx_gn_run cl_first
.text
.globl ctx_gn_run
.type ctx_gn_run, @function
ctx_gn_run:
    movq 96(%r14), %rcx
    cmpq 56(%r14), %rcx
    jb ctx_gn_run__old
    leaq -25165824(%rsp), %rcx
    cmpq 56(%r14), %rcx
    jae ctx_gn_run__floor
    movq 56(%r14), %rcx
ctx_gn_run__floor:
    movq %rcx, 4000(%r14)
    movq %rsp, 3920(%r14)
    movl %edi, 4016(%r14)
    movq %rbx, 3992(%r14)
    movq %r12, 4008(%r14)
    movq %rbp, 4024(%r14)
    jmp ctx_gn
ctx_gn_run__old:
    cmpq $1, 96(%r14)
    je ctx_gn_run__thirty
    leaq -25165824(%rsp), %rcx
    cmpq 56(%r14), %rcx
    jae ctx_gn_run__oldfloor
ctx_gn_run__thirty:
    movq 56(%r14), %rcx
ctx_gn_run__oldfloor:
    movq %rcx, 4000(%r14)
    jmp ctx_gn_old
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
    retq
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
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
.size ctx_gn_run, .-ctx_gn_run
.globl cl_first
.type cl_first, @function
cl_first:
    movq 57741312(%r14), %rax
    cmpq $0, 64(%r14)
    jl cl_leave
    testl $2, %eax
    jne cl_first__old
    movq 3936(%r14), %rcx
    orq 3944(%r14), %rcx
    je cl_first__old
    movq %rsp, %rcx
    subq $16777216, %rcx
    cmpq 56(%r14), %rcx
    jb cl_first__stack
    movq 72(%r14), %rcx
    shrq $4, %rcx
    addq $4194303, %rcx
    cmpl %ecx, 3908(%r14)
    jae cl_first__spent
cl_first__old:
    cmpq 56(%r14), %rsp
    jb cl_leave
    testl $4, %eax
    jne cl_leave
    orl $4, %eax
    jmp cl_first__start
cl_first__spent:
    testl $8, %eax
    jne cl_first__walks
    cmpl $-2, 3908(%r14)
    je cl_first__block
cl_first__walks:
    orl $2, %eax
    jmp cl_first__start
cl_first__stack:
    testl $8, %eax
    jne cl_first__walks
cl_first__block:
    orl $8, %eax
cl_first__start:
    movq %rax, 57741312(%r14)
    movq 57738432(%r14), %rsp
    callq cap_restart
    movq 57741312(%r14), %rax
    testl $8, %eax
    je cl_first__no8
    subq $1, 96(%r14)
cl_first__no8:
    testl $2, %eax
    je cl_first__no2
    movq $1, 96(%r14)
    movq $0, 3976(%r14)
cl_first__no2:
    testl $4, %eax
    jne cl_again_more__wide
    callq cap_tiers
    callq drv_fold
    jmp cl_again__out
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
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
.size cl_first, .-cl_first
.globl inst_rev_was_n
.type inst_rev_was_n, @function
inst_rev_was_n:
    leaq (%r13,%rdi), %rdx
    movq %rbp, %rcx
    shlq $32, %rcx
    addq %rdi, %rcx
    imulq $-1640531535, %rcx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jne inst_rev_was_n__miss
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_rev_was_n__miss:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_was_b__miss
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_was_n__notapp
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__app_fc
    callq inst_rev_was_n
inst_rev_was_n__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_n__app_av
    callq inst_rev_was_n
inst_rev_was_n__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_was_n__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_was_n__nbeh
inst_rev_was_n__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_was_n__out
    callq st_mk_app_swk
inst_rev_was_n__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_rev_was_n__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_was_n__nbeho
inst_rev_was_n__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_was_n__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_rev_was_n__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_was_n__ntab
    jmp inst_rev_was_n__nbehk
inst_rev_was_n__nnew:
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
    retq
    retq
    retq
inst_rev_was_n__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_n__app_av
    callq inst_rev_was_n
    jmp inst_rev_was_n__app_a
inst_rev_was_n__app_ac:
    movl %edi, %eax
    jmp inst_rev_was_n__app_a
inst_rev_was_n__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_rev_was_n__app_a
inst_rev_was_n__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_was_n__bin
    cmpb $7, %al
    je inst_rev_was_n__bin
    cmpb $1, %al
    je inst_rev_was_n__bvar
    cmpb $8, %al
    je inst_rev_was_n__let
    cmpb $11, %al
    je inst_rev_was_n__proj
    movl %edi, %eax
    retq
inst_rev_was_n__bvar:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    retq
inst_rev_was_n__bin:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_n__bin_tv
    callq inst_rev_was_n
    movl %eax, %edi
inst_rev_was_n__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_was_n__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_n__bin_bv
    addq 3648(%r14), %r13
    callq inst_rev_was_n
inst_rev_was_n__bin_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_was_n__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_was_n__bin_pi
    callq st_mk_lam
    jmp inst_rev_was_n__out3
inst_rev_was_n__bin_pi:
    callq st_mk_pi
inst_rev_was_n__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_was_n__out
inst_rev_was_n__bin_tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_was_n__bin_tw:
    movl %eax, %edi
    jmp inst_rev_was_n__bin_t
inst_rev_was_n__bin_bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_was_n__bin_bw:
    movl %eax, %edi
    jmp inst_rev_was_n__bin_b
inst_rev_was_n__let:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__let_t
    callq inst_rev_was_n
    movl %eax, %edi
inst_rev_was_n__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__let_v
    callq inst_rev_was_n
    movl %eax, %edi
inst_rev_was_n__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_was_n__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_n__let_b
    addq 3648(%r14), %r13
    callq inst_rev_was_n
inst_rev_was_n__let_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_was_n__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_was_n__out3
inst_rev_was_n__proj:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_was_n
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_was_n__out3
inst_rev_was_n__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_was_n__bin_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_was_n__bin_z
inst_rev_was_n__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_was_n__let_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_was_n__let_z
    retq
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movl $0, %eax
    retq
.size inst_rev_was_n, .-inst_rev_was_n
.globl inst_rev_was_b
.type inst_rev_was_b, @function
inst_rev_was_b:
    leaq (%r13,%rdi), %rdx
    movq %rbp, %rcx
    shlq $32, %rcx
    addq %rdi, %rcx
    imulq $-1640531535, %rcx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jne inst_rev_was_b__miss
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_rev_was_b__miss:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_was_b__notapp
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__app_fc
    callq inst_rev_was_b
inst_rev_was_b__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    jne inst_rev_was_b__app_call
inst_rev_was_b__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_was_b__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_was_b__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_was_b__nbeh
inst_rev_was_b__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_was_b__out
    callq st_mk_app_swk
inst_rev_was_b__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_rev_was_b__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_was_b__nbeho
inst_rev_was_b__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_was_b__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_rev_was_b__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_was_b__ntab
    jmp inst_rev_was_b__nbehk
inst_rev_was_b__nnew:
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
    retq
    retq
    retq
inst_rev_was_b__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_b__app_av
inst_rev_was_b__app_call:
    callq inst_rev_was_b
    jmp inst_rev_was_b__app_a
inst_rev_was_b__app_ac:
    movl %edi, %eax
    jmp inst_rev_was_b__app_a
inst_rev_was_b__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_was_b__bin
    cmpb $7, %al
    je inst_rev_was_b__bin
    cmpb $1, %al
    je inst_rev_was_b__bvar
    cmpb $8, %al
    je inst_rev_was_b__let
    cmpb $11, %al
    je inst_rev_was_b__proj
    movl %edi, %eax
    retq
inst_rev_was_b__bvar:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    retq
inst_rev_was_b__bin:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_b__bin_tv
    callq inst_rev_was_b
    movl %eax, %edi
inst_rev_was_b__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_was_b__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_was_b__bin_bv
    addq 3648(%r14), %r13
    callq inst_rev_was_b
inst_rev_was_b__bin_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_was_b__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_was_b__bin_pi
    callq st_mk_lam
    jmp inst_rev_was_b__out3
inst_rev_was_b__bin_pi:
    callq st_mk_pi
inst_rev_was_b__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_was_b__out
inst_rev_was_b__bin_tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_was_b__bin_tw:
    movl %eax, %edi
    jmp inst_rev_was_b__bin_t
inst_rev_was_b__bin_bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_was_b__bin_bw:
    movl %eax, %edi
    jmp inst_rev_was_b__bin_b
inst_rev_was_b__let:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__let_t
    callq inst_rev_was_b
    movl %eax, %edi
inst_rev_was_b__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__let_v
    callq inst_rev_was_b
    movl %eax, %edi
inst_rev_was_b__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_was_b__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_was_b__let_b
    addq 3648(%r14), %r13
    callq inst_rev_was_b
inst_rev_was_b__let_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_was_b__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_was_b__out3
inst_rev_was_b__proj:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_was_b
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_was_b__out3
inst_rev_was_b__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_was_b__bin_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_was_b__bin_z
inst_rev_was_b__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_was_b__let_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_was_b__let_z
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movl $0, %eax
    retq
.size inst_rev_was_b, .-inst_rev_was_b
.globl inst_lr_was
.type inst_lr_was, @function
inst_lr_was:
    leaq (%r13,%rdi), %rdx
    movq %rbp, %rcx
    shlq $32, %rcx
    addq %rdi, %rcx
    imulq $-1640531535, %rcx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jne inst_lr_was__miss
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_lr_was__miss:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_lr_was_b__miss
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, (%r15,%rdi,4)
    jne inst_lr_was__notapp
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__fl
    callq inst_lr_was
inst_lr_was__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__an
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__al
    callq inst_lr_was
inst_lr_was__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_was__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_was__nbeh
inst_lr_was__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_was__out
    callq st_mk_app_swk
inst_lr_was__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_lr_was__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__fr
inst_lr_was__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__fw
inst_lr_was__fr:
    callq inst_rev_was_n
    jmp inst_lr_was__fw
inst_lr_was__fs:
    movl %edi, %eax
    jmp inst_lr_was__fw
inst_lr_was__fl:
    callq inst_lr_lc
    jmp inst_lr_was__fw
inst_lr_was__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__ar
inst_lr_was__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__app
inst_lr_was__ar:
    callq inst_rev_was_n
    jmp inst_lr_was__app
inst_lr_was__as:
    movl %edi, %eax
    jmp inst_lr_was__app
inst_lr_was__al:
    callq inst_lr_lc
    jmp inst_lr_was__app
inst_lr_was__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_was__nbeho
inst_lr_was__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_was__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_lr_was__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_was__ntab
    jmp inst_lr_was__nbehk
inst_lr_was__nnew:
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
    retq
    retq
inst_lr_was__notapp:
    subq $16, %rsp
    movzbl (%r15,%rbx,4), %eax
    cmpl $11, %eax
    je inst_lr_was__proj
    cmpq $65534, %rbp
    jae cl_exhausted
    cmpl $8, %eax
    je inst_lr_was__let
    movl 4(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__tn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__tl
    callq inst_lr_was
inst_lr_was__tw:
    movl %eax, 0(%rsp)
    movl 8(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__bl
    callq inst_lr_was
inst_lr_was__bw:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl %eax, %esi
    cmpb $6, (%r15,%rbx,4)
    jne inst_lr_was__pi
    callq st_mk_lam
    addq $16, %rsp
    jmp inst_lr_was__out
inst_lr_was__pi:
    callq st_mk_pi
    addq $16, %rsp
    jmp inst_lr_was__out
inst_lr_was__tn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__ts
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__tr
inst_lr_was__tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__tw
inst_lr_was__tr:
    callq inst_rev_was_n
    jmp inst_lr_was__tw
inst_lr_was__ts:
    movl %edi, %eax
    jmp inst_lr_was__tw
inst_lr_was__tl:
    callq inst_lr_lc
    jmp inst_lr_was__tw
inst_lr_was__bn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__bs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__br
inst_lr_was__bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__bw
inst_lr_was__br:
    callq inst_rev_was_n
    jmp inst_lr_was__bw
inst_lr_was__bs:
    movl %edi, %eax
    jmp inst_lr_was__bw
inst_lr_was__bl:
    callq inst_lr_lc
    jmp inst_lr_was__bw
inst_lr_was__proj:
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__xn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__xl
    callq inst_lr_was
inst_lr_was__xw:
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    addq $16, %rsp
    jmp inst_lr_was__out
inst_lr_was__xn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__xs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__xr
inst_lr_was__xv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__xw
inst_lr_was__xr:
    callq inst_rev_was_n
    jmp inst_lr_was__xw
inst_lr_was__xs:
    movl %edi, %eax
    jmp inst_lr_was__xw
inst_lr_was__xl:
    callq inst_lr_lc
    jmp inst_lr_was__xw
inst_lr_was__let:
    movl 8(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__un
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__ul
    callq inst_lr_was
inst_lr_was__uw:
    movl %eax, 0(%rsp)
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__vn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__vl
    callq inst_lr_was
inst_lr_was__vw:
    movl %eax, 4(%rsp)
    movl 24(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_was__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__wl
    callq inst_lr_was
inst_lr_was__ww:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, %edx
    callq st_mk_let
    addq $16, %rsp
    jmp inst_lr_was__out
inst_lr_was__un:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__us
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__ur
inst_lr_was__uv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__uw
inst_lr_was__ur:
    callq inst_rev_was_n
    jmp inst_lr_was__uw
inst_lr_was__us:
    movl %edi, %eax
    jmp inst_lr_was__uw
inst_lr_was__ul:
    callq inst_lr_lc
    jmp inst_lr_was__uw
inst_lr_was__vn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__vs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__vr
inst_lr_was__vv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__vw
inst_lr_was__vr:
    callq inst_rev_was_n
    jmp inst_lr_was__vw
inst_lr_was__vs:
    movl %edi, %eax
    jmp inst_lr_was__vw
inst_lr_was__vl:
    callq inst_lr_lc
    jmp inst_lr_was__vw
inst_lr_was__wn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was__ws
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was__wr
inst_lr_was__wv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was__ww
inst_lr_was__wr:
    callq inst_rev_was_n
    jmp inst_lr_was__ww
inst_lr_was__ws:
    movl %edi, %eax
    jmp inst_lr_was__ww
inst_lr_was__wl:
    callq inst_lr_lc
    jmp inst_lr_was__ww
    movl $0, %eax
    retq
    retq
    retq
.size inst_lr_was, .-inst_lr_was
.globl inst_lr_was_b
.type inst_lr_was_b, @function
inst_lr_was_b:
    leaq (%r13,%rdi), %rdx
    movq %rbp, %rcx
    shlq $32, %rcx
    addq %rdi, %rcx
    imulq $-1640531535, %rcx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jne inst_lr_was_b__miss
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_lr_was_b__miss:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, (%r15,%rdi,4)
    jne inst_lr_was_b__notapp
    movl 4(%r15,%rdi,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__fn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__fl
    callq inst_lr_was_b
inst_lr_was_b__fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    testl $512, (%r15,%rdi,4)
    jne inst_lr_was_b__ap
inst_lr_was_b__an:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__as
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__ar
inst_lr_was_b__av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_lr_was_b__app:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_lr_was_b__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_was_b__nbeh
inst_lr_was_b__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_lr_was_b__out
    callq st_mk_app_swk
inst_lr_was_b__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_lr_was_b__ar:
    callq inst_rev_was_b
    jmp inst_lr_was_b__app
inst_lr_was_b__fn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__fs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__fr
inst_lr_was_b__fv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__fw
inst_lr_was_b__fr:
    callq inst_rev_was_b
    jmp inst_lr_was_b__fw
inst_lr_was_b__fs:
    movl %edi, %eax
    jmp inst_lr_was_b__fw
inst_lr_was_b__fl:
    callq inst_lr_lc
    jmp inst_lr_was_b__fw
inst_lr_was_b__ap:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__al
    callq inst_lr_was_b
    jmp inst_lr_was_b__app
inst_lr_was_b__as:
    movl %edi, %eax
    jmp inst_lr_was_b__app
inst_lr_was_b__al:
    callq inst_lr_lc
    jmp inst_lr_was_b__app
inst_lr_was_b__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_lr_was_b__nbeho
inst_lr_was_b__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_lr_was_b__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_lr_was_b__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_lr_was_b__ntab
    jmp inst_lr_was_b__nbehk
inst_lr_was_b__nnew:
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
    retq
    retq
inst_lr_was_b__notapp:
    subq $16, %rsp
    movzbl (%r15,%rbx,4), %eax
    cmpl $11, %eax
    je inst_lr_was_b__proj
    cmpq $65534, %rbp
    jae cl_exhausted
    cmpl $8, %eax
    je inst_lr_was_b__let
    movl 4(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__tn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__tl
    callq inst_lr_was_b
inst_lr_was_b__tw:
    movl %eax, 0(%rsp)
    movl 8(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__bn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__bl
    callq inst_lr_was_b
inst_lr_was_b__bw:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl %eax, %esi
    cmpb $6, (%r15,%rbx,4)
    jne inst_lr_was_b__pi
    callq st_mk_lam
    addq $16, %rsp
    jmp inst_lr_was_b__out
inst_lr_was_b__pi:
    callq st_mk_pi
    addq $16, %rsp
    jmp inst_lr_was_b__out
inst_lr_was_b__tn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__ts
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__tr
inst_lr_was_b__tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__tw
inst_lr_was_b__tr:
    callq inst_rev_was_b
    jmp inst_lr_was_b__tw
inst_lr_was_b__ts:
    movl %edi, %eax
    jmp inst_lr_was_b__tw
inst_lr_was_b__tl:
    callq inst_lr_lc
    jmp inst_lr_was_b__tw
inst_lr_was_b__bn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__bs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__br
inst_lr_was_b__bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__bw
inst_lr_was_b__br:
    callq inst_rev_was_b
    jmp inst_lr_was_b__bw
inst_lr_was_b__bs:
    movl %edi, %eax
    jmp inst_lr_was_b__bw
inst_lr_was_b__bl:
    callq inst_lr_lc
    jmp inst_lr_was_b__bw
inst_lr_was_b__proj:
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__xn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__xl
    callq inst_lr_was_b
inst_lr_was_b__xw:
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    movl %eax, %edx
    callq st_mk_proj
    addq $16, %rsp
    jmp inst_lr_was_b__out
inst_lr_was_b__xn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__xs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__xr
inst_lr_was_b__xv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__xw
inst_lr_was_b__xr:
    callq inst_rev_was_b
    jmp inst_lr_was_b__xw
inst_lr_was_b__xs:
    movl %edi, %eax
    jmp inst_lr_was_b__xw
inst_lr_was_b__xl:
    callq inst_lr_lc
    jmp inst_lr_was_b__xw
inst_lr_was_b__let:
    movl 8(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__un
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__ul
    callq inst_lr_was_b
inst_lr_was_b__uw:
    movl %eax, 0(%rsp)
    movl 12(%r15,%rbx,4), %edi
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__vn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__vl
    callq inst_lr_was_b
inst_lr_was_b__vw:
    movl %eax, 4(%rsp)
    movl 24(%r15,%rbx,4), %edi
    addq $1, %rbp
    addq 3648(%r14), %r13
    testl $512, (%r15,%rdi,4)
    je inst_lr_was_b__wn
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__wl
    callq inst_lr_was_b
inst_lr_was_b__ww:
    subq 3648(%r14), %r13
    subq $1, %rbp
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, %edx
    callq st_mk_let
    addq $16, %rsp
    jmp inst_lr_was_b__out
inst_lr_was_b__un:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__us
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__ur
inst_lr_was_b__uv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__uw
inst_lr_was_b__ur:
    callq inst_rev_was_b
    jmp inst_lr_was_b__uw
inst_lr_was_b__us:
    movl %edi, %eax
    jmp inst_lr_was_b__uw
inst_lr_was_b__ul:
    callq inst_lr_lc
    jmp inst_lr_was_b__uw
inst_lr_was_b__vn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__vs
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__vr
inst_lr_was_b__vv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__vw
inst_lr_was_b__vr:
    callq inst_rev_was_b
    jmp inst_lr_was_b__vw
inst_lr_was_b__vs:
    movl %edi, %eax
    jmp inst_lr_was_b__vw
inst_lr_was_b__vl:
    callq inst_lr_lc
    jmp inst_lr_was_b__vw
inst_lr_was_b__wn:
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_lr_was_b__ws
    cmpb $1, (%r15,%rdi,4)
    jne inst_lr_was_b__wr
inst_lr_was_b__wv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_lr_was_b__ww
inst_lr_was_b__wr:
    callq inst_rev_was_b
    jmp inst_lr_was_b__ww
inst_lr_was_b__ws:
    movl %edi, %eax
    jmp inst_lr_was_b__ww
inst_lr_was_b__wl:
    callq inst_lr_lc
    jmp inst_lr_was_b__ww
    retq
    retq
    retq
    movl $0, %eax
    retq
    retq
    retq
.size inst_lr_was_b, .-inst_lr_was_b
