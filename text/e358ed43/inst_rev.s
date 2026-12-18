# @function inst_rev_range inst1 inst_rev_go

.text
.globl inst_rev_range
.type inst_rev_range, @function
inst_rev_range:
    movl %edi, %eax
    testq %rdx, %rdx
    je inst_rev_range__ret
    movzwl 2(%r15,%rdi,4), %r8d
    cmpq $65535, %r8
    jae inst_rev_range__go
    cmpq %rcx, %r8
    jbe inst_rev_range__ret
inst_rev_range__go:
    cmpq $65535, %rcx
    jae cl_exhausted
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    movq %rcx, %rsi
    subq $8, %rsp
    callq inst_rev_go
    addq $8, %rsp
inst_rev_range__ret:
    retq
.size inst_rev_range, .-inst_rev_range
.globl inst1
.type inst1, @function
inst1:
    movl %esi, 464(%r14)
    leaq 468(%r14), %rsi
    movq %rdx, %rcx
    movl $1, %edx
    subq $8, %rsp
    callq inst_rev_range
    addq $8, %rsp
    retq
.size inst1, .-inst1
.globl inst_rev_go
.type inst_rev_go, @function
inst_rev_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    jne inst_rev_go__notapp
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_rev_go__app_f
    movq %rbp, %rsi
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__app_f:
    movl %edi, %r12d
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_rev_go__app_a
    movq %rbp, %rsi
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__app_a:
    movl %edi, %esi
    movl %r12d, %edi
    callq st_mk_app
    popq %r12
    popq %rbp
    popq %rbx
    retq
inst_rev_go__notapp:
    cmpb $1, %al
    je inst_rev_go__bvar
    cmpb $6, %al
    je inst_rev_go__bin
    cmpb $7, %al
    je inst_rev_go__bin
    cmpb $8, %al
    je inst_rev_go__let
    cmpb $11, %al
    je inst_rev_go__proj
    movl %edi, %eax
    retq
inst_rev_go__bvar:
    movq 8(%r15,%rdi,4), %rcx
    subq %rsi, %rcx
    movq 456(%r14), %rdx
    cmpq %rdx, %rcx
    jae inst_rev_go__lower
    movq 448(%r14), %r8
    movq %rcx, %r9
    negq %r9
    movl -4(%r8,%r9,4), %eax
    testq %rcx, %rcx
    je inst_rev_go__bvret
    movzwl 2(%r15,%rax,4), %r9d
    cmpq %rsi, %r9
    jbe inst_rev_go__bvret
    pushq %rdx
    movq %rcx, 456(%r14)
    movl %eax, %edi
    callq inst_rev_go
    popq %rdx
    movq %rdx, 456(%r14)
inst_rev_go__bvret:
    retq
inst_rev_go__lower:
    movq 8(%r15,%rdi,4), %rdi
    subq %rdx, %rdi
    subq $8, %rsp
    callq st_mk_bvar
    addq $8, %rsp
    retq
inst_rev_go__bin:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_rev_go__bin_t
    movq %rbp, %rsi
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__bin_t:
    movl %edi, %r12d
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae cl_exhausted
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_rev_go__bin_b
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__bin_b:
    movl %edi, %esi
    movl %r12d, %edi
    cmpb $6, 0(%r15,%rbx,4)
    jne inst_rev_go__bin_pi
    callq st_mk_lam
    jmp inst_rev_go__out
inst_rev_go__bin_pi:
    callq st_mk_pi
    jmp inst_rev_go__out
inst_rev_go__let:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_rev_go__let_t
    movq %rbp, %rsi
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__let_t:
    movl %edi, %r12d
    movl 12(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rbp, %rax
    jbe inst_rev_go__let_v
    movq %rbp, %rsi
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__let_v:
    shlq $32, %rdi
    orq %rdi, %r12
    leaq 1(%rbp), %rsi
    cmpq $65535, %rsi
    jae cl_exhausted
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rsi, %rax
    jbe inst_rev_go__let_b
    callq inst_rev_go
    movl %eax, %edi
inst_rev_go__let_b:
    movl %edi, %edx
    movl %r12d, %edi
    movq %r12, %rsi
    shrq $32, %rsi
    callq st_mk_let
    jmp inst_rev_go__out
inst_rev_go__proj:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movl 12(%r15,%rbx,4), %edi
    callq inst_rev_go
    movl %eax, %edx
    movl 8(%r15,%rbx,4), %edi
    movq 24(%r15,%rbx,4), %rsi
    callq st_mk_proj
inst_rev_go__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size inst_rev_go, .-inst_rev_go
