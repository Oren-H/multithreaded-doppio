# @function lift_loose lift_go lift_go_e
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
    cmpq %rdx, 3145728(%rcx)
    jne lift_go__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 3145736(%rcx)
    jne lift_go__miss
    movl 3145740(%rcx), %eax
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
    movq %rdx, 3145728(%rcx)
    movl 532(%r14), %r9d
    movl %r9d, 3145736(%rcx)
    movl %eax, 3145740(%rcx)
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
    jmp st_mk_bvar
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
    jae lift_go__bin_e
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
    jae lift_go__let_e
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
lift_go__bin_e:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne lift_go__bin_b
    callq lift_go_e
    movl %eax, %edi
    jmp lift_go__bin_b
lift_go__let_e:
    movl 24(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne lift_go__let_b
    callq lift_go_e
    movl %eax, %edi
    jmp lift_go__let_b
.size lift_go, .-lift_go
.globl lift_go_e
.type lift_go_e, @function
lift_go_e:
    cmpb $1, 0(%r15,%rdi,4)
    je lift_go_e__bvar
    movl $65535, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rcx
    imulq %rdx, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    cmpq %rdx, 3145728(%rcx)
    jne lift_go_e__miss
    movl 532(%r14), %r9d
    cmpl %r9d, 3145736(%rcx)
    jne lift_go_e__miss
    movl 3145740(%rcx), %eax
    retq
lift_go_e__bvar:
    movq 8(%r15,%rdi,4), %rcx
    cmpq $65535, %rcx
    jae cl_exhausted
    movl %edi, %eax
    retq
lift_go_e__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rdx
    pushq %rcx
    pushq %rbx
    movq %rdi, %rbx
    movl 0(%r15,%rbx,4), %eax
    cmpb $5, %al
    je lift_go_e__app
    cmpb $6, %al
    je lift_go_e__bin
    cmpb $7, %al
    je lift_go_e__bin
    cmpb $8, %al
    je lift_go_e__let
    cmpb $11, %al
    je lift_go_e__proj
    jmp lift_go_e__out
lift_go_e__app:
    movl 4(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne lift_go_e__app_a
    callq lift_go_e
lift_go_e__app_a:
    movl 8(%r15,%rbx,4), %edi
    jmp lift_go_e__last
lift_go_e__bin:
    movl 4(%r15,%rbx,4), %edi
    jmp lift_go_e__last
lift_go_e__let:
    movl 8(%r15,%rbx,4), %edi
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne lift_go_e__let_v
    callq lift_go_e
lift_go_e__let_v:
    movl 12(%r15,%rbx,4), %edi
    jmp lift_go_e__last
lift_go_e__proj:
    movl 12(%r15,%rbx,4), %edi
lift_go_e__last:
    movzwl 2(%r15,%rdi,4), %eax
    cmpl $65535, %eax
    jne lift_go_e__out
    callq lift_go_e
lift_go_e__out:
    movl %ebx, %eax
    popq %rbx
    popq %rcx
    popq %rdx
    movq %rdx, 3145728(%rcx)
    movl 532(%r14), %r9d
    movl %r9d, 3145736(%rcx)
    movl %eax, 3145740(%rcx)
    retq
.size lift_go_e, .-lift_go_e
