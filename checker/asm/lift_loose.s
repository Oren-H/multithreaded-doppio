# @function lift_loose lift_go

.text
.globl lift_loose
.type lift_loose, @function
lift_loose:
    movl %edi, %eax
    testq %rsi, %rsi
    je lift_loose__ret
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae lift_loose__go
    cmpq %rdx, %r8
    jbe lift_loose__ret
lift_loose__go:
    cmpq $65535, %rdx
    jae cl_exhausted
    movq %rsi, %r8
    shrq $32, %r8
    jne cl_exhausted
    addl $1, 532(%r14)
    jb lift_loose__wrap
lift_loose__run:
    pushq %r13
    movq %rsi, %r13
    movq %rdx, %rsi
    callq lift_go
    popq %r13
lift_loose__ret:
    retq
lift_loose__wrap:
    subq $8, %rsp
    callq walk_wrap
    addq $8, %rsp
    jmp lift_loose__run
.size lift_loose, .-lift_loose
.globl lift_go
.type lift_go, @function
lift_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $1, %al
    je lift_go__bvar
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $3145728, %rcx
    cmpq %rdx, 0(%rcx)
    jne lift_go__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 8(%rcx)
    jne lift_go__miss
    movl 12(%rcx), %eax
    retq
lift_go__miss:
    pushq %rdx
    pushq %rcx
    cmpb $5, %al
    jne lift_go__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe lift_go__app_f
    movq %rbp, %rsi
    callq lift_go
    movl %eax, %edi
lift_go__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe lift_go__app_a
    movq %rbp, %rsi
    callq lift_go
    movl %eax, %edi
lift_go__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
lift_go__out:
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
lift_go__notapp:
    cmpb $6, %al
    je lift_go__bin
    cmpb $7, %al
    je lift_go__bin
    cmpb $8, %al
    je lift_go__let
    cmpb $11, %al
    je lift_go__proj
    addq $16, %rsp
    movl %edi, %eax
    retq
lift_go__bvar:
    movq 8(%r15,%rdi,4), %rdi
    addq %r13, %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
lift_go__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe lift_go__bin_t
    movq %rbp, %rsi
    callq lift_go
    movl %eax, %edi
lift_go__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae cl_exhausted
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe lift_go__bin_b
    callq lift_go
    movl %eax, %edi
lift_go__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne lift_go__bin_pi
    callq st_mk_lam
    jmp lift_go__out
lift_go__bin_pi:
    callq st_mk_pi
    jmp lift_go__out
lift_go__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe lift_go__let_t
    movq %rbp, %rsi
    callq lift_go
    movl %eax, %edi
lift_go__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe lift_go__let_v
    movq %rbp, %rsi
    callq lift_go
    movl %eax, %edi
lift_go__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae cl_exhausted
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe lift_go__let_b
    callq lift_go
    movl %eax, %edi
lift_go__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp lift_go__out
lift_go__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq lift_go
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
    jmp lift_go__out
.size lift_go, .-lift_go
