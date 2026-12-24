# @function inst_rev_range_m inst_rev_range_c inst1_m inst_rev_go_m inst_rev_go_n inst_rev_go_b inst_rev_n_old inst_rev_n_clear inst_rev_go_p inst_rev_go_e
.text
.globl inst_rev_range_m
.type inst_rev_range_m, @function
inst_rev_range_m:
    movzwl 2(%r15,%rdi,4), %r8d
    cmpl $65535, %r8d
    je inst_rev_range_m__open
    subq %rcx, %r8
    jbe inst_rev_range_c
    cmpq %rdx, %r8
    ja inst_rev_range_m__open
    cmpq $32, %r8
    ja inst_rev_range_m__open
    negq %r8
    xorl %r10d, %r10d
inst_rev_range_m__vt:
    movl (%rsi,%r8,4), %eax
    orl (%r15,%rax,4), %r10d
    addq $1, %r8
    jne inst_rev_range_m__vt
    cmpl $65535, %r10d
    jbe inst_rev_range_c
inst_rev_range_m__open:
    testq %rdx, %rdx
    je inst_rev_range_c
    cmpq $65535, %rcx
    jae inst_rev_range_c
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %rbp
    pushq %r13
    subq $8, %rsp
    movq %rcx, %rbp
    movq %rdx, %rcx
    movl $1, 3644(%r14)
    callq inst_rev_n_old
    callq inst_rev_go_m
    addq $8, %rsp
    popq %r13
    popq %rbp
    retq
.size inst_rev_range_m, .-inst_rev_range_m
.globl inst_rev_range_c
.type inst_rev_range_c, @function
inst_rev_range_c:
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq %rcx, %r8
    jbe inst_low__lo
inst_rev_range_c__go:
    cmpb $80, 1(%r15,%rdi,4)
    jb inst_low
inst_rev_range_c__kept:
    leaq -1(%rdx), %r8
    cmpq $3, %r8
    ja inst_rev_range_c__kb
    leaq (%rdx,%rcx,8), %r10
    shlq $32, %r10
    orq %rdi, %r10
    xorl %eax, %eax
    movl -4(%rsi), %r11d
    cmpq $2, %rdx
    jb inst_rev_range_c__ima
    movq -8(%rsi), %r11
    cmpq $3, %rdx
    jb inst_rev_range_c__ima
    movl -12(%rsi), %eax
    je inst_rev_range_c__ima
    movq -16(%rsi), %rax
inst_rev_range_c__ima:
    imulq $1821285621, %r10, %r9
    addq %r11, %r9
    imulq $1821285621, %r9, %r9
    addq %rax, %r9
    movl %r9d, %r8d
    imulq $-1640531535, %r9, %r9
    shrq $37, %r9
    andq 3616(%r14), %r9
    cmpb %r8b, 276828160(%r14,%r9)
    jne inst_rev_range_c__imtag
    shlq $5, %r9
    addq 920(%r14), %r9
    cmpq %r10, (%r9)
    jne inst_rev_range_c__imobs
    cmpq %r11, 8(%r9)
    jne inst_rev_range_c__imobs
    cmpq %rax, 16(%r9)
    jne inst_rev_range_c__imobs
    movq 24(%r9), %rax
    retq
inst_rev_range_c__imtag:
    movb %r8b, 276828160(%r14,%r9)
    shlq $5, %r9
    addq 920(%r14), %r9
inst_rev_range_c__imobs:
    movq %r10, (%r9)
    movq %r11, 8(%r9)
    movq %rax, 16(%r9)
inst_rev_range_c__imrun:
    leaq 4096(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    movq %r9, 3584(%r14)
    pushq %rbp
    movq %rcx, %rbp
    movzwl 2(%r15,%rdi,4), %r8d
    subq %rcx, %r8
    cmpq %rdx, %r8
    ja inst_rev_range_c__genm
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_range_c__mmplain
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %r13
    subq $8, %rsp
    addl $65536, 3640(%r14)
    jb inst_rev_range_c__mmwrap
inst_rev_range_c__mmrun:
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    imulq $40503, %rbp, %rcx
    subq %rcx, %r13
    callq wk_walk_n
    addq $8, %rsp
    popq %r13
    popq %rbp
    movq 3584(%r14), %r8
    movq %rax, 24(%r8)
    retq
inst_rev_range_c__mmwrap:
    addq $16, %rsp
    callq wk_clear
    pushq %r13
    subq $8, %rsp
    jmp inst_rev_range_c__mmrun
inst_rev_range_c__genm:
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rcx
    movl $1, 3644(%r14)
    callq inst_rev_n_old
    callq inst_rev_go_m
    addq $8, %rsp
    popq %r13
    popq %rbp
    jmp inst_rev_range_c__mmret
inst_rev_range_c__mmplain:
    movq %r12, 448(%r14)
    leaq (%rsi,%rcx,4), %r12
    callq inst_rev_go_p
    movq 448(%r14), %r12
    popq %rbp
inst_rev_range_c__mmret:
    movq 3584(%r14), %r8
    movq %rax, 24(%r8)
    retq
inst_rev_range_c__kb:
    cmpq $11, %r8
    ja inst_rev_range_c__kl
    leaq (%rdx,%rcx,8), %r10
    shlq $32, %r10
    orq %rdi, %r10
    movq -8(%rsi), %r11
    movq -16(%rsi), %rax
    movl -20(%rsi), %r8d
    cmpq $5, %rdx
    je inst_rev_range_c__kba
    movq -24(%rsi), %r8
inst_rev_range_c__kba:
    imulq $1821285621, %r10, %r9
    addq %r11, %r9
    imulq $1821285621, %r9, %r9
    addq %rax, %r9
    imulq $1821285621, %r9, %r9
    addq %r8, %r9
    movl %r9d, %edi
    imulq $-1640531535, %r9, %r9
    shrq $38, %r9
    andq 3624(%r14), %r9
    cmpb %dil, 277352448(%r14,%r9)
    jne inst_rev_range_c__kbtag
    movl %r10d, %edi
    shlq $6, %r9
    addq 3608(%r14), %r9
    cmpq %r10, (%r9)
    jne inst_rev_range_c__kbobs
    cmpq %r11, 8(%r9)
    jne inst_rev_range_c__kbobs
    cmpq %rax, 16(%r9)
    jne inst_rev_range_c__kbobs
    cmpq %r8, 24(%r9)
    jne inst_rev_range_c__kbobs
    cmpq $6, %rdx
    ja inst_rev_range_c__kc
    cmpq $0, 40(%r9)
    jne inst_rev_range_c__kzm4
inst_rev_range_c__kz5:
    cmpq $0, 48(%r9)
    jne inst_rev_range_c__kzm5
inst_rev_range_c__kz6:
    cmpq $0, 56(%r9)
    jne inst_rev_range_c__kzm6
inst_rev_range_c__kchit:
    movq 32(%r9), %rax
    retq
inst_rev_range_c__kbtag:
    movb %dil, 277352448(%r14,%r9)
    movl %r10d, %edi
    shlq $6, %r9
    addq 3608(%r14), %r9
inst_rev_range_c__kbobs:
    movq %r10, (%r9)
    movq %r11, 8(%r9)
    movq %rax, 16(%r9)
    movq %r8, 24(%r9)
    cmpq $6, %rdx
    ja inst_rev_range_c__kcobs
inst_rev_range_c__kzm4:
    movq $0, 40(%r9)
inst_rev_range_c__kzm5:
    movq $0, 48(%r9)
inst_rev_range_c__kzm6:
    movq $0, 56(%r9)
inst_rev_range_c__kcrun:
    leaq 8(%r9), %r9
    jmp inst_rev_range_c__imrun
inst_rev_range_c__kc:
    movl -28(%rsi), %r8d
    cmpq $7, %rdx
    je inst_rev_range_c__kc4
    movq -32(%rsi), %r8
inst_rev_range_c__kc4:
    cmpq %r8, 40(%r9)
    jne inst_rev_range_c__kcm4
    cmpq $8, %rdx
    jbe inst_rev_range_c__kz5
    movl -36(%rsi), %r8d
    cmpq $9, %rdx
    je inst_rev_range_c__kc5
    movq -40(%rsi), %r8
inst_rev_range_c__kc5:
    cmpq %r8, 48(%r9)
    jne inst_rev_range_c__kcm5
    cmpq $10, %rdx
    jbe inst_rev_range_c__kz6
    movl -44(%rsi), %r8d
    cmpq $11, %rdx
    je inst_rev_range_c__kc6
    movq -48(%rsi), %r8
inst_rev_range_c__kc6:
    cmpq %r8, 56(%r9)
    jne inst_rev_range_c__kcm6
    jmp inst_rev_range_c__kchit
inst_rev_range_c__kcobs:
    movl -28(%rsi), %r8d
    cmpq $7, %rdx
    je inst_rev_range_c__kcm4
    movq -32(%rsi), %r8
inst_rev_range_c__kcm4:
    movq %r8, 40(%r9)
    cmpq $8, %rdx
    jbe inst_rev_range_c__kzm5
    movl -36(%rsi), %r8d
    cmpq $9, %rdx
    je inst_rev_range_c__kcm5
    movq -40(%rsi), %r8
inst_rev_range_c__kcm5:
    movq %r8, 48(%r9)
    cmpq $10, %rdx
    jbe inst_rev_range_c__kzm6
    movl -44(%rsi), %r8d
    cmpq $11, %rdx
    je inst_rev_range_c__kcm6
    movq -48(%rsi), %r8
inst_rev_range_c__kcm6:
    movq %r8, 56(%r9)
    jmp inst_rev_range_c__kcrun
inst_rev_range_c__kl:
    cmpq $31, %r8
    ja inst_rev_range_c__base
    testq %rcx, %rcx
    jne inst_rev_range_c__base
    movq %rdx, %r10
    shlq $32, %r10
    orq %rdi, %r10
    movq %rdx, %r11
    negq %r11
    movq (%rsi,%r11,4), %rax
    imulq $1821285621, %r10, %r9
    addq -8(%rsi), %r9
    imulq $1821285621, %r9, %r9
    addq -16(%rsi), %r9
    imulq $1821285621, %r9, %r9
    addq -24(%rsi), %r9
    imulq $1821285621, %r9, %r9
    addq %rax, %r9
    imulq $-1640531535, %r9, %r9
    shrq $54, %r9
    leaq (%r9,%r9,8), %r9
    shlq $4, %r9
    leaq 2490368(%r14,%r9), %r9
    shrq %r8
    movq %r8, %r11
    negq %r11
    cmpq %r10, (%r9)
    jne inst_rev_range_c__klobs
    cmpq %rax, 16(%r9)
    jne inst_rev_range_c__klobs
inst_rev_range_c__klcmp:
    movq (%rsi,%r11,8), %rax
    cmpq %rax, 144(%r9,%r11,8)
    jne inst_rev_range_c__klput
    addq $1, %r11
    jne inst_rev_range_c__klcmp
    movq 8(%r9), %rax
    retq
inst_rev_range_c__klobs:
    movq %r10, (%r9)
    movq %rax, 16(%r9)
inst_rev_range_c__klput:
    movq (%rsi,%r11,8), %rax
    movq %rax, 144(%r9,%r11,8)
    addq $1, %r11
    jne inst_rev_range_c__klput
    leaq -16(%r9), %r9
    jmp inst_rev_range_c__imrun
inst_rev_range_c__base:
    testq %rdx, %rdx
    je inst_rev_range_c__ret0
    leaq 4096(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    pushq %rbp
    movq %rcx, %rbp
    movzwl 2(%r15,%rdi,4), %r8d
    cmpl $65535, %r8d
    je inst_rev_range_c__gen
    subq %rcx, %r8
    cmpq %rdx, %r8
    ja inst_rev_range_c__gen
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_range_c__plain
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %r13
    subq $8, %rsp
    addl $65536, 3640(%r14)
    jb inst_rev_range_c__wrap
inst_rev_range_c__run:
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    imulq $40503, %rbp, %rcx
    subq %rcx, %r13
    callq wk_walk_n
    addq $8, %rsp
    popq %r13
    popq %rbp
    retq
inst_rev_range_c__wrap:
    addq $16, %rsp
    callq wk_clear
    pushq %r13
    subq $8, %rsp
    jmp inst_rev_range_c__run
inst_rev_range_c__gen:
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rcx
    movl $1, 3644(%r14)
    callq inst_rev_n_old
    callq inst_rev_go_m
    addq $8, %rsp
    popq %r13
    popq %rbp
    retq
inst_rev_range_c__plain:
    movq %r12, 448(%r14)
    leaq (%rsi,%rcx,4), %r12
    callq inst_rev_go_p
    movq 448(%r14), %r12
    popq %rbp
inst_rev_range_c__ret:
    retq
inst_rev_range_c__ret0:
    movl %edi, %eax
    retq
    movl $0, %eax
    xorl %eax, %eax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    xorl %eax, %eax
    xorl %eax, %eax
    xorl %eax, %eax
.size inst_rev_range_c, .-inst_rev_range_c
.globl inst1_m
.type inst1_m, @function
inst1_m:
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq %rdx, %r8
    ja inst1_m__go
    cmpq $65535, %r8
    jb inst1_m__ret
inst1_m__go:
    cmpq $65534, %rdx
    jae cl_exhausted
    leaq 1(,%rdx,8), %r10
    shlq $32, %r10
    orq %rdi, %r10
    movl %esi, %r11d
    imulq $1821285621, %r10, %r9
    addq %r11, %r9
    imulq $1821285621, %r9, %r9
    movl %r9d, %r8d
    imulq $-1640531535, %r9, %r9
    shrq $37, %r9
    andq 3616(%r14), %r9
    cmpb %r8b, 276828160(%r14,%r9)
    jne inst1_m__imtag
    shlq $5, %r9
    addq 920(%r14), %r9
    cmpq %r10, (%r9)
    jne inst1_m__imobs
    cmpq %r11, 8(%r9)
    jne inst1_m__imobs
    cmpq $0, 16(%r9)
    jne inst1_m__imobs
    movq 24(%r9), %rax
    retq
inst1_m__imtag:
    movb %r8b, 276828160(%r14,%r9)
    shlq $5, %r9
    addq 920(%r14), %r9
inst1_m__imobs:
    movq %r10, (%r9)
    movq %r11, 8(%r9)
    movq $0, 16(%r9)
inst1_m__imrun:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %r9, 3584(%r14)
    addl $65536, 3640(%r14)
    jb inst1_m__mmwrap
inst1_m__mmrun:
    movl %esi, 464(%r14)
    leaq 468(%r14), %r8
    movq %r8, 448(%r14)
    movl $1, %r8d
    movq %r8, 456(%r14)
    pushq %rbp
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rbp
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    imulq $40503, %rbp, %rcx
    subq %rcx, %r13
    movzwl 2(%r15,%rdi,4), %r8d
    subq %rbp, %r8
    cmpq $1, %r8
    ja inst1_m__gen
    movl %esi, %r8d
    cmpw $0, 2(%r15,%r8,4)
    jne inst1_m__gen
    callq wk_walk_n
inst1_m__mmb:
    addq $8, %rsp
    popq %r13
    popq %rbp
inst1_m__mmret:
    movq 3584(%r14), %r8
    movq %rax, 24(%r8)
    retq
inst1_m__gen:
    movl $1, %ecx
    movl $1, 3644(%r14)
    callq inst_rev_n_old
    callq inst_rev_go_m
    jmp inst1_m__mmb
inst1_m__mmwrap:
    subq $8, %rsp
    callq wk_clear
    addq $8, %rsp
    jmp inst1_m__mmrun
inst1_m__ret:
    movl %edi, %eax
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
.size inst1_m, .-inst1_m
.globl inst_rev_go_m
.type inst_rev_go_m, @function
inst_rev_go_m:
    movq 3840(%r14), %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 0(%rcx)
    jne inst_rev_go_m__miss
    cmpl %r13d, 8(%rcx)
    jne inst_rev_go_m__miss
    movl 12(%rcx), %eax
    retq
inst_rev_go_m__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_m__notapp
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__app_fc
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_m__app_fv
    callq inst_rev_go_m
inst_rev_go_m__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_m__app_av
    callq inst_rev_go_m
inst_rev_go_m__app_a:
    movl %eax, %ecx
    cmpl %ebx, %ecx
    cmovbl %ebx, %ecx
    shlq $32, %rax
    leaq (%rax,%rbx), %r9
    leaq 3(%rcx), %rcx
    cmpq 72(%r14), %rcx
    je inst_rev_go_m__nnew
    cmpq %r9, 4(%r15,%rcx,4)
    je inst_rev_go_m__nbeh
inst_rev_go_m__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_m__out
    callq st_mk_app_swk
inst_rev_go_m__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl %r13d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_rev_go_m__nbeh:
    cmpb $5, -12(%r15,%rcx,4)
    jne inst_rev_go_m__nbeho
inst_rev_go_m__nbehk:
    cmpb $5, 0(%r15,%rcx,4)
    jne inst_rev_go_m__ntab
    movl %ecx, %eax
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl %r13d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_rev_go_m__nbeho:
    movzbl -12(%r15,%rcx,4), %eax
    subl $6, %eax
    cmpl $1, %eax
    ja inst_rev_go_m__ntab
    jmp inst_rev_go_m__nbehk
inst_rev_go_m__nnew:
    movl 0(%r15,%rbx,4), %esi
    shrq $32, %rax
    movl 0(%r15,%rax,4), %r10d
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
    cmpq 88(%r14), %rcx
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rcx,4)
    movq %r9, 4(%r15,%rcx,4)
    movl %ecx, %eax
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl %r13d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_rev_go_m__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_m__app_av
    callq inst_rev_go_m
    jmp inst_rev_go_m__app_a
inst_rev_go_m__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_m__app_a
inst_rev_go_m__app_av:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__app_ax
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_rev_go_m__app_a
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__app_a
inst_rev_go_m__app_ax:
    callq inst_rev_go_m
    jmp inst_rev_go_m__app_a
inst_rev_go_m__app_fv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__app_fx
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_rev_go_m__app_fw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__app_fw
inst_rev_go_m__app_fx:
    callq inst_rev_go_m
    jmp inst_rev_go_m__app_fw
inst_rev_go_m__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_go_m__bin
    cmpb $7, %al
    je inst_rev_go_m__bin
    cmpb $1, %al
    je inst_rev_go_m__bvar
    cmpb $8, %al
    je inst_rev_go_m__let
    cmpb $11, %al
    je inst_rev_go_m__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
inst_rev_go_m__bvar:
    addq $16, %rsp
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__lower
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_rev_go_m__bvret
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__bvret
    negq %rcx
    pushq 456(%r14)
    pushq 3840(%r14)
    subq $8, %rsp
    movq %rcx, 456(%r14)
    movq %rcx, %r8
    shlq $48, %r8
    movq %rbp, %r9
    shlq $32, %r9
    orq %r9, %r8
    movq %r8, 3840(%r14)
    movl %eax, %edi
    callq inst_rev_go_m
    addq $8, %rsp
    popq %rdx
    movq %rdx, 3840(%r14)
    popq %rdx
    movq %rdx, 456(%r14)
    retq
inst_rev_go_m__bvret:
    retq
inst_rev_go_m__lower:
    movq 8(%r15,%rdi,4), %rdi
    subq 456(%r14), %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
inst_rev_go_m__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_m__bin_tv
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_m__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_m__bin_bv
    addl $1, 3844(%r14)
    callq inst_rev_go_m
    subl $1, 3844(%r14)
    movl %eax, %edi
inst_rev_go_m__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_m__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_m__out3
inst_rev_go_m__bin_pi:
    callq st_mk_pi
inst_rev_go_m__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_go_m__out
inst_rev_go_m__bin_tv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__bin_tx
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_rev_go_m__bin_tw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__bin_tw
inst_rev_go_m__bin_tx:
    callq inst_rev_go_m
inst_rev_go_m__bin_tw:
    movl %eax, %edi
    jmp inst_rev_go_m__bin_t
inst_rev_go_m__bin_bv:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__bin_bx
    movq 448(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %eax
    je inst_rev_go_m__bin_bw
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__bin_bw
inst_rev_go_m__bin_bx:
    addl $1, 3844(%r14)
    callq inst_rev_go_m
    subl $1, 3844(%r14)
inst_rev_go_m__bin_bw:
    movl %eax, %edi
    jmp inst_rev_go_m__bin_b
inst_rev_go_m__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__let_t
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__let_v
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_m__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__let_b
    addl $1, 3844(%r14)
    callq inst_rev_go_m
    subl $1, 3844(%r14)
    movl %eax, %edi
inst_rev_go_m__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_m__out3
inst_rev_go_m__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_go_m
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_go_m__out3
inst_rev_go_m__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_m__bin_b
    addl $1, 3844(%r14)
    callq inst_rev_go_e
    subl $1, 3844(%r14)
    movl %eax, %edi
    jmp inst_rev_go_m__bin_b
inst_rev_go_m__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_m__let_b
    addl $1, 3844(%r14)
    callq inst_rev_go_e
    subl $1, 3844(%r14)
    movl %eax, %edi
    jmp inst_rev_go_m__let_b
.size inst_rev_go_m, .-inst_rev_go_m
.globl inst_rev_go_n
.type inst_rev_go_n, @function
inst_rev_go_n:
    leaq (%r13,%rdi), %rdx
    leal (%rdx,%rdx), %ecx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb inst_rev_go_n__miss
    ja wk_over_n
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_rev_go_n__miss:
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_go_b__miss
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_n__notapp
    cmpq 96(%r14), %rsp
    jb inst_rev_go_d
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__app_fc
    callq inst_rev_go_q
inst_rev_go_n__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_n__app_av
    callq inst_rev_go_n
inst_rev_go_n__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_n__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_n__nbeh
inst_rev_go_n__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_n__out
    callq st_mk_app_swk
inst_rev_go_n__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_rev_go_n__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_n__nbeho
inst_rev_go_n__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_n__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_rev_go_n__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_n__ntab
    jmp inst_rev_go_n__nbehk
inst_rev_go_n__nnew:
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
inst_rev_go_n__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_n__app_av
    callq inst_rev_go_n
    jmp inst_rev_go_n__app_a
inst_rev_go_n__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_n__app_a
inst_rev_go_n__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    jmp inst_rev_go_n__app_a
inst_rev_go_n__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_go_n__bin
    cmpb $7, %al
    je inst_rev_go_n__bin
    cmpb $1, %al
    je inst_rev_go_n__bvar
    cmpb $8, %al
    je inst_rev_go_n__let
    cmpb $11, %al
    je inst_rev_go_n__proj
    movl %edi, %eax
    retq
inst_rev_go_n__bvar:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    retq
inst_rev_go_n__bin:
    cmpq 96(%r14), %rsp
    jb inst_rev_go_d
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_n__bin_tv
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_n__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_n__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_n__bin_bv
    addq 3648(%r14), %r13
    callq inst_rev_go_n
inst_rev_go_n__bin_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_n__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_n__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_n__out3
inst_rev_go_n__bin_pi:
    callq st_mk_pi
inst_rev_go_n__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_go_n__out
inst_rev_go_n__bin_tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_n__bin_tw:
    movl %eax, %edi
    jmp inst_rev_go_n__bin_t
inst_rev_go_n__bin_bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_n__bin_bw:
    movl %eax, %edi
    jmp inst_rev_go_n__bin_b
inst_rev_go_n__let:
    cmpq 96(%r14), %rsp
    jb inst_rev_go_d
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__let_t
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_n__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__let_v
    callq inst_rev_go_n
    movl %eax, %edi
inst_rev_go_n__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_n__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_n__let_b
    addq 3648(%r14), %r13
    callq inst_rev_go_n
inst_rev_go_n__let_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_n__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_n__out3
inst_rev_go_n__proj:
    cmpq 96(%r14), %rsp
    jb inst_rev_go_d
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
    jmp inst_rev_go_n__out3
inst_rev_go_n__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_n__bin_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_n__bin_z
inst_rev_go_n__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_n__let_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_n__let_z
    retq
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movl $0, %eax
    retq
.size inst_rev_go_n, .-inst_rev_go_n
.globl inst_rev_go_b
.type inst_rev_go_b, @function
inst_rev_go_b:
    leaq (%r13,%rdi), %rdx
    leal (%rdx,%rdx), %ecx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    jb inst_rev_go_b__miss
    ja wk_over_b
    movl 278921224(%r14,%rcx,8), %eax
    retq
inst_rev_go_b__miss:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_b__notapp
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 4(%r15,%rdi,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__app_fc
    callq inst_rev_go_r
inst_rev_go_b__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    jne inst_rev_go_b__app_call
inst_rev_go_b__app_av:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_b__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_b__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_b__nbeh
inst_rev_go_b__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_b__out
    callq st_mk_app_swk
inst_rev_go_b__out:
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
inst_rev_go_b__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_b__nbeho
inst_rev_go_b__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_b__ntab
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
    retq
    retq
inst_rev_go_b__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_b__ntab
    jmp inst_rev_go_b__nbehk
inst_rev_go_b__nnew:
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
inst_rev_go_b__app_fc:
    xchgq %rbx, %rdi
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_b__app_av
inst_rev_go_b__app_call:
    callq inst_rev_go_b
    jmp inst_rev_go_b__app_a
inst_rev_go_b__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_b__app_a
inst_rev_go_b__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $6, %al
    je inst_rev_go_b__bin
    cmpb $7, %al
    je inst_rev_go_b__bin
    cmpb $1, %al
    je inst_rev_go_b__bvar
    cmpb $8, %al
    je inst_rev_go_b__let
    cmpb $11, %al
    je inst_rev_go_b__proj
    movl %edi, %eax
    retq
inst_rev_go_b__bvar:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
    retq
inst_rev_go_b__bin:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_b__bin_tv
    callq inst_rev_go_b
    movl %eax, %edi
inst_rev_go_b__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_b__bin_e
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_b__bin_bv
    addq 3648(%r14), %r13
    callq inst_rev_go_b
inst_rev_go_b__bin_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_b__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_b__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_b__out3
inst_rev_go_b__bin_pi:
    callq st_mk_pi
inst_rev_go_b__out3:
    popq %r12
    popq %rbp
    jmp inst_rev_go_b__out
inst_rev_go_b__bin_tv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_b__bin_tw:
    movl %eax, %edi
    jmp inst_rev_go_b__bin_t
inst_rev_go_b__bin_bv:
    movq %rbp, %rcx
    subq 8(%r15,%rdi,4), %rcx
    movq 448(%r14), %r8
    movl -4(%r8,%rcx,4), %eax
inst_rev_go_b__bin_bw:
    movl %eax, %edi
    jmp inst_rev_go_b__bin_b
inst_rev_go_b__let:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__let_t
    callq inst_rev_go_b
    movl %eax, %edi
inst_rev_go_b__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__let_v
    callq inst_rev_go_b
    movl %eax, %edi
inst_rev_go_b__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae inst_rev_go_b__let_e
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_b__let_b
    addq 3648(%r14), %r13
    callq inst_rev_go_b
inst_rev_go_b__let_z:
    subq 3648(%r14), %r13
    movl %eax, %edi
inst_rev_go_b__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_b__out3
inst_rev_go_b__proj:
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_go_b
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_go_b__out3
inst_rev_go_b__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_b__bin_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_b__bin_z
inst_rev_go_b__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_b__let_b
    movq 456(%r14), %rcx
    callq inst_rev_n_old
    callq inst_rev_go_e
    movl 3640(%r14), %r13d
    subq %rbp, %r13
    shlq $32, %r13
    movl $2654364105, %ecx
    subq %rcx, %r13
    jmp inst_rev_go_b__let_z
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
.size inst_rev_go_b, .-inst_rev_go_b
.globl inst_rev_n_old
.type inst_rev_n_old, @function
inst_rev_n_old:
    cmpq $65536, %rcx
    jb inst_rev_n_old__key
    xorl %ecx, %ecx
inst_rev_n_old__key:
    shlq $48, %rcx
    movq %rbp, %r9
    shlq $32, %r9
    orq %r9, %rcx
    movq %rcx, 3840(%r14)
    movl 3640(%r14), %r8d
    cmpl 3644(%r14), %r8d
    je inst_rev_n_old__have
    movl %r8d, 3644(%r14)
    addl $1, 532(%r14)
    jb inst_rev_n_old__wrap
inst_rev_n_old__have:
    movl 532(%r14), %r13d
    retq
inst_rev_n_old__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp inst_rev_n_old__have
.size inst_rev_n_old, .-inst_rev_n_old
.globl inst_rev_n_clear
.type inst_rev_n_clear, @function
inst_rev_n_clear:
    movq %rdi, %r10
    movq %rsi, %r11
    subq $8, %rsp
    leaq 278921216(%r14), %rdi
    movl $2097152, %esi
    callq cap_zero_words
    addq $8, %rsp
    movq %r10, %rdi
    movq %r11, %rsi
    movl $65536, 3640(%r14)
    movl $0, 3644(%r14)
    retq
.size inst_rev_n_clear, .-inst_rev_n_clear
.globl inst_rev_go_p
.type inst_rev_go_p, @function
inst_rev_go_p:
    cmpb $5, 0(%r15,%rdi,4)
    jne inst_rev_go_p__notapp
    movl 4(%r15,%rdi,4), %esi
    cmpw %bp, 2(%r15,%rsi,4)
    ja inst_rev_go_p__app_g
    movl 8(%r15,%rdi,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    jne inst_rev_go_p__app_gc
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
inst_rev_go_p__app_e:
    imulq $1073741824, %rax, %rcx
    leaq (%rsi,%rcx,4), %r9
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    jne inst_rev_go_p__etn
    retq
inst_rev_go_p__etn:
    movl %eax, %r11d
    movq %rcx, %rax
    shrq $30, %rax
    cmpl %esi, %eax
    cmovbl %esi, %eax
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_p__enew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_p__ebeh
inst_rev_go_p__etab:
    movl %r11d, %eax
    jmp st_mk_app_swk
inst_rev_go_p__ebeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_p__ebeho
inst_rev_go_p__ebehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_p__etab
    retq
    retq
inst_rev_go_p__ebeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_p__etab
    jmp inst_rev_go_p__ebehk
inst_rev_go_p__enew:
    movl 0(%r15,%rsi,4), %esi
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
    retq
    retq
    retq
inst_rev_go_p__app_gc:
    pushq %rbx
    movl %esi, %ebx
    callq inst_rev_go_p
    jmp inst_rev_go_p__app_a
inst_rev_go_p__app_g:
    pushq %rbx
    movq %rdi, %rbx
    movl %esi, %edi
    callq inst_rev_go_p
inst_rev_go_p__app_fw:
    movl 8(%r15,%rbx,4), %edi
    movl %eax, %ebx
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__app_ac
    cmpb $1, 0(%r15,%rdi,4)
    jne inst_rev_go_p__app_call
inst_rev_go_p__app_av:
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
inst_rev_go_p__app_a:
    imulq $1073741824, %rax, %rcx
    cmpl %ebx, %eax
    cmovbl %ebx, %eax
    leaq (%rbx,%rcx,4), %r9
    leaq 3(%rax), %rax
    cmpq 72(%r14), %rax
    je inst_rev_go_p__nnew
    cmpq %r9, 4(%r15,%rax,4)
    je inst_rev_go_p__nbeh
inst_rev_go_p__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    jne inst_rev_go_p__appk
    popq %rbx
    retq
inst_rev_go_p__appk:
    popq %rbx
    jmp st_mk_app_swk
inst_rev_go_p__nbeh:
    cmpb $5, -12(%r15,%rax,4)
    jne inst_rev_go_p__nbeho
inst_rev_go_p__nbehk:
    cmpb $5, 0(%r15,%rax,4)
    jne inst_rev_go_p__ntab
    popq %rbx
    retq
    retq
inst_rev_go_p__nbeho:
    movzbl -12(%r15,%rax,4), %ecx
    subl $6, %ecx
    cmpl $1, %ecx
    ja inst_rev_go_p__ntab
    jmp inst_rev_go_p__nbehk
inst_rev_go_p__nnew:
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
    retq
    retq
    retq
inst_rev_go_p__app_ac:
    movl %edi, %eax
    jmp inst_rev_go_p__app_a
inst_rev_go_p__app_call:
    callq inst_rev_go_p
    jmp inst_rev_go_p__app_a
inst_rev_go_p__notapp:
    movl 0(%r15,%rdi,4), %eax
    cmpb $1, %al
    je inst_rev_go_p__bvar
    cmpb $6, %al
    je inst_rev_go_p__bin
    cmpb $7, %al
    je inst_rev_go_p__bin
    cmpb $8, %al
    je inst_rev_go_p__let
    cmpb $11, %al
    je inst_rev_go_p__proj
    movl %edi, %eax
    retq
inst_rev_go_p__bvar:
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
    retq
inst_rev_go_p__bin:
    pushq %rbx
    pushq %rbp
    pushq %r13
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__bin_t
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_p__bin_tv
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__bin_t:
    movl %edi, %r13d
    leaq 1(%rbp), %rbp
    addq $4, %r12
    cmpq $65535, %rbp
    jae cl_exhausted
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__bin_b
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_p__bin_bv
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__bin_b:
    movl %edi, %esi
    movl %r13d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_p__bin_pi
    callq st_mk_lam
    subq $4, %r12
    jmp inst_rev_go_p__out
inst_rev_go_p__bin_pi:
    callq st_mk_pi
    subq $4, %r12
    jmp inst_rev_go_p__out
inst_rev_go_p__bin_tv:
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
inst_rev_go_p__bin_tw:
    movl %eax, %edi
    jmp inst_rev_go_p__bin_t
inst_rev_go_p__bin_bv:
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
inst_rev_go_p__bin_bw:
    movl %eax, %edi
    jmp inst_rev_go_p__bin_b
inst_rev_go_p__let:
    pushq %rbx
    pushq %rbp
    pushq %r13
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_t
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_t:
    movl %edi, %r13d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_v
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_v:
    shlq $32, %rdi
    orq %rdi, %r13
    leaq 1(%rbp), %rbp
    addq $4, %r12
    cmpq $65535, %rbp
    jae cl_exhausted
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_b
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_b:
    movl %edi, %edx
    movl %r13d, %edi
    movq %r13, %rsi
    shrq $32, %rsi
    callq st_mk_let
    subq $4, %r12
    jmp inst_rev_go_p__out
inst_rev_go_p__proj:
    pushq %rbx
    pushq %rbp
    pushq %r13
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_p__proj_xv
    callq inst_rev_go_p
inst_rev_go_p__proj_x:
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
inst_rev_go_p__out:
    popq %r13
    popq %rbp
    popq %rbx
    retq
inst_rev_go_p__proj_xv:
    movslq 4(%r15,%rdi,4), %rcx
    movl -4(%r12,%rcx,4), %eax
    jmp inst_rev_go_p__proj_x
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
.size inst_rev_go_p, .-inst_rev_go_p
.globl inst_rev_go_e
.type inst_rev_go_e, @function
inst_rev_go_e:
    cmpb $1, 0(%r15,%rdi,4)
    je inst_rev_go_e__bvar
    movq 3840(%r14), %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 0(%rcx)
    jne inst_rev_go_e__miss
    cmpl %r13d, 8(%rcx)
    jne inst_rev_go_e__miss
    movl 12(%rcx), %eax
    retq
inst_rev_go_e__bvar:
    movl %edi, %eax
    movq 8(%r15,%rdi,4), %rcx
    cmpq $65535, %rcx
    jne inst_rev_go_e__ret
    movq 448(%r14), %r8
    movl -4(%r8), %eax
inst_rev_go_e__ret:
    retq
inst_rev_go_e__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 0(%r15,%rbx,4), %eax
    cmpb $5, %al
    je inst_rev_go_e__app
    cmpb $6, %al
    je inst_rev_go_e__bin
    cmpb $7, %al
    je inst_rev_go_e__bin
    cmpb $8, %al
    je inst_rev_go_e__let
    cmpb $11, %al
    je inst_rev_go_e__proj
    movl %ebx, %eax
inst_rev_go_e__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl %r13d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_rev_go_e__app:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__app_f
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__app_a
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
    jmp inst_rev_go_e__out
inst_rev_go_e__bin:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__bin_t
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__bin_t:
    movl 8(%r15,%rbx,4), %esi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_e__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_e__out
inst_rev_go_e__bin_pi:
    callq st_mk_pi
    jmp inst_rev_go_e__out
inst_rev_go_e__let:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__let_t
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__let_v
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__let_v:
    movl %edi, %esi
    movl %r12d, %edi
    movl 24(%r15,%rbx,4), %edx
    callq st_mk_let
    jmp inst_rev_go_e__out
inst_rev_go_e__proj:
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_rev_go_e__proj_e
    callq inst_rev_go_e
    movl %eax, %edi
inst_rev_go_e__proj_e:
    movl %edi, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_rev_go_e__out
.size inst_rev_go_e, .-inst_rev_go_e
