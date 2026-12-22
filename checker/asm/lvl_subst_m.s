# @function lvl_subst_m lvl_subst_m_go
.text
.globl lvl_subst_m
.type lvl_subst_m, @function
lvl_subst_m:
    movl %ecx, %eax
    cmpb $20, 0(%r15,%rax,4)
    jne lvl_subst_m__np
    movl 8(%r15,%rax,4), %r9d
    cmpl (%rdi), %r9d
    jne lvl_subst_m__ret0
    movl (%rsi), %eax
lvl_subst_m__ret0:
    retq
lvl_subst_m__np:
    testl $512, 0(%r15,%rax,4)
    je lvl_subst_m__ret0
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    subq $2048, %rsp
    movl (%rdi), %ebx
    movl (%rsi), %ebp
    movq %rsp, %r12
    xorl %edx, %edx
    xorl %r8d, %r8d
lvl_subst_m__zero:
    movq %rdx, (%r12,%r8,8)
    addq $1, %r8
    cmpq $256, %r8
    jne lvl_subst_m__zero
    movl %ecx, %edi
    callq lvl_subst_m_go
    addq $2048, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size lvl_subst_m, .-lvl_subst_m
.globl lvl_subst_m_go
.type lvl_subst_m_go, @function
lvl_subst_m_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 0(%r15,%rdi,4), %ecx
    cmpl $20, %ecx
    je lvl_subst_m_go__param
    testl $512, 0(%r15,%rdi,4)
    je lvl_subst_m_go__self
    cmpl $17, %ecx
    je lvl_subst_m_go__succ
    movabsq $11400714819323198485, %rax
    imulq %rdi, %rax
    shrq $56, %rax
    movq (%r12,%rax,8), %rcx
    cmpl %edi, %ecx
    jne lvl_subst_m_go__walk
lvl_subst_m_go__hit:
    movq %rcx, %rax
    shrq $32, %rax
    retq
lvl_subst_m_go__param:
    cmpl 8(%r15,%rdi,4), %ebx
    jne lvl_subst_m_go__self
    movl %ebp, %eax
    retq
lvl_subst_m_go__self:
    movl %edi, %eax
    retq
lvl_subst_m_go__succ:
    pushq %r13
    movl %edi, %r13d
    movl 8(%r15,%rdi,4), %edi
    callq lvl_subst_m_go
    cmpl 8(%r15,%r13,4), %eax
    je lvl_subst_m_go__succ_same
    movl %eax, %edi
    popq %r13
    jmp st_mk_lsucc
lvl_subst_m_go__succ_same:
    movl %r13d, %eax
    popq %r13
    retq
lvl_subst_m_go__walk:
    pushq %r13
    subq $16, %rsp
    movl %edi, %r13d
    movl 8(%r15,%rdi,4), %edi
    callq lvl_subst_m_go
    movl %eax, (%rsp)
    movl 12(%r15,%r13,4), %edi
    callq lvl_subst_m_go
    movl %eax, %esi
    movl (%rsp), %edi
    cmpl 8(%r15,%r13,4), %edi
    jne lvl_subst_m_go__mk
    cmpl 12(%r15,%r13,4), %esi
    jne lvl_subst_m_go__mk
    movl %r13d, %eax
    jmp lvl_subst_m_go__put
lvl_subst_m_go__mk:
    cmpb $18, 0(%r15,%r13,4)
    jne lvl_subst_m_go__imax
    callq st_mk_lmax
    jmp lvl_subst_m_go__put
lvl_subst_m_go__imax:
    callq st_mk_limax
lvl_subst_m_go__put:
    movabsq $11400714819323198485, %rcx
    imulq %r13, %rcx
    shrq $56, %rcx
    movl %eax, %edx
    shlq $32, %rdx
    orq %r13, %rdx
    movq %rdx, (%r12,%rcx,8)
    addq $16, %rsp
    popq %r13
    retq
.size lvl_subst_m_go, .-lvl_subst_m_go
