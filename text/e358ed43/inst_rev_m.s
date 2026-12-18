# @function inst_rev_range_m inst1_m inst_rev_go_m inst_rev_go_p

.text
.globl inst_rev_range_m
.type inst_rev_range_m, @function
inst_rev_range_m:
    movl %edi, %eax
    testq %rdx, %rdx
    je inst_rev_range_m__ret
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae inst_rev_range_m__go
    cmpq %rcx, %r8
    jbe inst_rev_range_m__ret
inst_rev_range_m__go:
    cmpq $65535, %rcx
    jae cl_exhausted
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %rbp
    movq %rcx, %rbp
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_range_m__plain
    cmpq $65536, %rdx
    jae inst_rev_range_m__plain
    movq %rdx, %r8
    shlq $48, %r8
    movq %r8, 3840(%r14)
    addl $1, 532(%r14)
    jb inst_rev_range_m__wrap
inst_rev_range_m__run:
    callq inst_rev_go_m
    popq %rbp
    retq
inst_rev_range_m__wrap:
    callq walk_wrap
    jmp inst_rev_range_m__run
inst_rev_range_m__plain:
    callq inst_rev_go_p
    popq %rbp
inst_rev_range_m__ret:
    retq
.size inst_rev_range_m, .-inst_rev_range_m
.globl inst1_m
.type inst1_m, @function
inst1_m:
    movl %edi, %eax
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae inst1_m__go
    cmpq %rdx, %r8
    jbe inst1_m__ret
inst1_m__go:
    cmpq $65535, %rdx
    jae cl_exhausted
    addl $1, 532(%r14)
    jb inst1_m__wrap
inst1_m__run:
    movl %esi, 464(%r14)
    leaq 468(%r14), %r8
    movq %r8, 448(%r14)
    movl $1, %r8d
    movq %r8, 456(%r14)
    shlq $48, %r8
    movq %r8, 3840(%r14)
    pushq %rbp
    movq %rdx, %rbp
    callq inst_rev_go_m
    popq %rbp
inst1_m__ret:
    retq
inst1_m__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp inst1_m__run
.size inst1_m, .-inst1_m
.globl inst_rev_go_m
.type inst_rev_go_m, @function
inst_rev_go_m:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $1, %al
    je inst_rev_go_m__bvar
    movq %rbp, %rdx
    shlq $32, %rdx
    orq 3840(%r14), %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 0(%rcx)
    jne inst_rev_go_m__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 8(%rcx)
    jne inst_rev_go_m__miss
    movl 12(%rcx), %eax
    retq
inst_rev_go_m__miss:
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne inst_rev_go_m__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__app_f
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__app_a
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__app_a:
    movq %rdi, %r9
    shlq $32, %r9
    orq %r12, %r9
    movabsq $11400714819323198485, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpl %r12d, 4(%r15,%rax,4)
    jne inst_rev_go_m__appk
    cmpl %edi, 8(%r15,%rax,4)
    je inst_rev_go_m__out
inst_rev_go_m__appk:
    movl %r12d, %esi
    callq st_mk_app_swk
inst_rev_go_m__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 0(%rcx)
    movl 532(%r14), %r9d
    movl %r9d, 8(%rcx)
    movl %eax, 12(%rcx)
    retq
inst_rev_go_m__notapp:
    cmpb $6, %al
    je inst_rev_go_m__bin
    cmpb $7, %al
    je inst_rev_go_m__bin
    cmpb $8, %al
    je inst_rev_go_m__let
    cmpb $11, %al
    je inst_rev_go_m__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
inst_rev_go_m__bvar:
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_m__lower
    movq 448(%r14), %r8
    movq %rcx, %r9
    negq %r9
    movl -4(%r8,%r9,4), %eax
    testq %rcx, %rcx
    je inst_rev_go_m__bvret
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_m__bvret
    pushq 456(%r14)
    movq %rcx, 456(%r14)
    movq %rcx, %r8
    shlq $48, %r8
    movq %r8, 3840(%r14)
    movl %eax, %edi
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_go_m__re_p
    callq inst_rev_go_m
    popq %rdx
    movq %rdx, 456(%r14)
    shlq $48, %rdx
    movq %rdx, 3840(%r14)
    retq
inst_rev_go_m__re_p:
    callq inst_rev_go_p
    popq %rdx
    movq %rdx, 456(%r14)
    shlq $48, %rdx
    movq %rdx, 3840(%r14)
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
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae cl_exhausted
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__bin_b
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_m__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_m__out
inst_rev_go_m__bin_pi:
    callq st_mk_pi
    jmp inst_rev_go_m__out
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
    jae cl_exhausted
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_m__let_b
    callq inst_rev_go_m
    movl %eax, %edi
inst_rev_go_m__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_m__out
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
    jmp inst_rev_go_m__out
.size inst_rev_go_m, .-inst_rev_go_m
.globl inst_rev_go_p
.type inst_rev_go_p, @function
inst_rev_go_p:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    jne inst_rev_go_p__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__app_f
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__app_a
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__app_a:
    movq %rdi, %r9
    shlq $32, %r9
    orq %r12, %r9
    movabsq $11400714819323198485, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
    movl (%r8,%rdx,4), %eax
    cmpl %r12d, 4(%r15,%rax,4)
    jne inst_rev_go_p__appk
    cmpl %edi, 8(%r15,%rax,4)
    jne inst_rev_go_p__appk
    popq %r12
    popq %rbp
    popq %rbx
    retq
inst_rev_go_p__appk:
    movl %r12d, %esi
    popq %r12
    popq %rbp
    popq %rbx
    jmp st_mk_app_swk
inst_rev_go_p__notapp:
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
    movq 8(%r15,%rdi,4), %rcx
    subq %rbp, %rcx
    cmpq 456(%r14), %rcx
    jae inst_rev_go_p__lower
    movq 448(%r14), %r8
    movq %rcx, %r9
    negq %r9
    movl -4(%r8,%r9,4), %eax
    testq %rcx, %rcx
    je inst_rev_go_p__bvret
    cmpw %bp, 2(%r15,%rax,4)
    jbe inst_rev_go_p__bvret
    pushq 456(%r14)
    movq %rcx, 456(%r14)
    movq %rcx, %r8
    shlq $48, %r8
    movq %r8, 3840(%r14)
    movl %eax, %edi
    cmpb $240, 1(%r15,%rdi,4)
    jb inst_rev_go_p__re_p
    addl $1, 532(%r14)
    jb inst_rev_go_p__wrap
inst_rev_go_p__re_m:
    callq inst_rev_go_m
    popq %rdx
    movq %rdx, 456(%r14)
    shlq $48, %rdx
    movq %rdx, 3840(%r14)
    retq
inst_rev_go_p__wrap:
    callq walk_wrap
    jmp inst_rev_go_p__re_m
inst_rev_go_p__re_p:
    callq inst_rev_go_p
    popq %rdx
    movq %rdx, 456(%r14)
    shlq $48, %rdx
    movq %rdx, 3840(%r14)
inst_rev_go_p__bvret:
    retq
inst_rev_go_p__lower:
    movq 8(%r15,%rdi,4), %rdi
    subq 456(%r14), %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
inst_rev_go_p__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 4(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__bin_t
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae cl_exhausted
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__bin_b
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go_p__bin_pi
    callq st_mk_lam
    jmp inst_rev_go_p__out
inst_rev_go_p__bin_pi:
    callq st_mk_pi
    jmp inst_rev_go_p__out
inst_rev_go_p__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 8(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_t
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_v
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rbp
    cmpq $65535, %rbp
    jae cl_exhausted
    movl 24(%r15,%rbx,4), %edi
    cmpw %bp, 2(%r15,%rdi,4)
    jbe inst_rev_go_p__let_b
    callq inst_rev_go_p
    movl %eax, %edi
inst_rev_go_p__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go_p__out
inst_rev_go_p__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_go_p
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
inst_rev_go_p__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size inst_rev_go_p, .-inst_rev_go_p
