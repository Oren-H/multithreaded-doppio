# @function inst_lift inst_lift_go inst_lift_go_e
.text
.globl inst_lift
.type inst_lift, @function
inst_lift:
    movl %edi, %eax
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae inst_lift__go
    cmpq %rcx, %r8
    jbe inst_lift__ret
inst_lift__go:
    cmpq $65535, %rcx
    jae cl_exhausted
    addl $1, 532(%r14)
    jb inst_lift__wrap
inst_lift__begun:
    movq %rdx, %r8
    shrq $32, %r8
    jne cl_exhausted
    movq %rsi, 472(%r14)
    movl %edx, 480(%r14)
    movl 532(%r14), %r8d
    movl %r8d, 484(%r14)
    movq %rcx, %rsi
    subq $8, %rsp
    callq inst_lift_go
    addq $8, %rsp
inst_lift__ret:
    retq
inst_lift__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp inst_lift__begun
.size inst_lift, .-inst_lift
.globl inst_lift_go
.type inst_lift_go, @function
inst_lift_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $1, %al
    je inst_lift_go__bvar
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 4194304(%rcx)
    jne inst_lift_go__miss
    movl 484(%r14), %r9d
    cmpl %r9d, 4194312(%rcx)
    jne inst_lift_go__miss
    movl 4194316(%rcx), %eax
    retq
inst_lift_go__miss:
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne inst_lift_go__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go__app_f
    movq %rbp, %rsi
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go__app_a
    movq %rbp, %rsi
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
inst_lift_go__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 4194304(%rcx)
    movl 484(%r14), %r9d
    movl %r9d, 4194312(%rcx)
    movl %eax, 4194316(%rcx)
    retq
inst_lift_go__notapp:
    cmpb $6, %al
    je inst_lift_go__bin
    cmpb $7, %al
    je inst_lift_go__bin
    cmpb $8, %al
    je inst_lift_go__let
    cmpb $11, %al
    je inst_lift_go__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
inst_lift_go__bvar:
    movq 8(%r15,%rdi,4), %rcx
    cmpq %rsi, %rcx
    jb inst_lift_go__self
    subq %rsi, %rcx
    movl 480(%r14), %edx
    cmpq %rdx, %rcx
    jae inst_lift_go__lower
    movq 472(%r14), %r8
    negq %rcx
    movl -4(%r8,%rcx,4), %edi
    xorl %edx, %edx
    subq $8, %rsp
    callq lift_loose
    addq $8, %rsp
    movl 532(%r14), %r8d
    cmpl %r8d, 484(%r14)
    ja inst_lift_go__carry
    retq
inst_lift_go__carry:
    movl %r8d, 484(%r14)
    retq
inst_lift_go__lower:
    movq 8(%r15,%rdi,4), %rdi
    subq %rdx, %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
inst_lift_go__self:
    movl %edi, %eax
    retq
inst_lift_go__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go__bin_t
    movq %rbp, %rsi
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae inst_lift_go__bin_e
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_lift_go__bin_b
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_lift_go__bin_pi
    callq st_mk_lam
    jmp inst_lift_go__out
inst_lift_go__bin_pi:
    callq st_mk_pi
    jmp inst_lift_go__out
inst_lift_go__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go__let_t
    movq %rbp, %rsi
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_lift_go__let_v
    movq %rbp, %rsi
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae inst_lift_go__let_e
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_lift_go__let_b
    callq inst_lift_go
    movl %eax, %edi
inst_lift_go__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_lift_go__out
inst_lift_go__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_lift_go
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_lift_go__out
inst_lift_go__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go__bin_b
    callq inst_lift_go_e
    movl %eax, %edi
    jmp inst_lift_go__bin_b
inst_lift_go__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go__let_b
    callq inst_lift_go_e
    movl %eax, %edi
    jmp inst_lift_go__let_b
.size inst_lift_go, .-inst_lift_go
.globl inst_lift_go_e
.type inst_lift_go_e, @function
inst_lift_go_e:
    cmpb $1, 0(%r15,%rdi,4)
    je inst_lift_go_e__bvar
    movl $65535, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 4194304(%rcx)
    jne inst_lift_go_e__miss
    movl 484(%r14), %r9d
    cmpl %r9d, 4194312(%rcx)
    jne inst_lift_go_e__miss
    movl 4194316(%rcx), %eax
    retq
inst_lift_go_e__bvar:
    movl $65535, %esi
    jmp inst_lift_go
inst_lift_go_e__miss:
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
    je inst_lift_go_e__app
    cmpb $6, %al
    je inst_lift_go_e__bin
    cmpb $7, %al
    je inst_lift_go_e__bin
    cmpb $8, %al
    je inst_lift_go_e__let
    cmpb $11, %al
    je inst_lift_go_e__proj
    movl %ebx, %eax
inst_lift_go_e__out:
    popq %r12
    popq %rbp
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 4194304(%rcx)
    movl 484(%r14), %r9d
    movl %r9d, 4194312(%rcx)
    movl %eax, 4194316(%rcx)
    retq
inst_lift_go_e__app:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__app_f
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__app_a
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
    jmp inst_lift_go_e__out
inst_lift_go_e__bin:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__bin_t
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__bin_t:
    movl 8(%r15,%rbx,4), %esi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_lift_go_e__bin_pi
    callq st_mk_lam
    jmp inst_lift_go_e__out
inst_lift_go_e__bin_pi:
    callq st_mk_pi
    jmp inst_lift_go_e__out
inst_lift_go_e__let:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__let_t
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__let_v
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__let_v:
    movl %edi, %esi
    movl %r12d, %edi
    movl 24(%r15,%rbx,4), %edx
    callq st_mk_let
    jmp inst_lift_go_e__out
inst_lift_go_e__proj:
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne inst_lift_go_e__proj_e
    callq inst_lift_go_e
    movl %eax, %edi
inst_lift_go_e__proj_e:
    movl %edi, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp inst_lift_go_e__out
.size inst_lift_go_e, .-inst_lift_go_e
