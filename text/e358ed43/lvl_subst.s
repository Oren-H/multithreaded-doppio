# @function lvl_subst lvl_subst_go

.text
.globl lvl_subst
.type lvl_subst, @function
lvl_subst:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movl %ecx, %edi
    callq lvl_subst_go
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size lvl_subst, .-lvl_subst
.globl lvl_subst_go
.type lvl_subst_go, @function
lvl_subst_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testl $512, 0(%r15,%rdi,4)
    je lvl_subst_go__self
    movzbl 0(%r15,%rdi,4), %ecx
    cmpl $20, %ecx
    je lvl_subst_go__param
    cmpl $17, %ecx
    je lvl_subst_go__succ
    cmpl $18, %ecx
    je lvl_subst_go__bin
    cmpl $19, %ecx
    je lvl_subst_go__bin
    cmpl $16, %ecx
    je lvl_subst_go__self
    jmp cl_exhausted
lvl_subst_go__param:
    movl 8(%r15,%rdi,4), %eax
    xorl %ecx, %ecx
lvl_subst_go__look:
    cmpq %r12, %rcx
    je lvl_subst_go__self
    cmpl (%rbx,%rcx,4), %eax
    je lvl_subst_go__found
    addq $1, %rcx
    jmp lvl_subst_go__look
lvl_subst_go__found:
    movl (%rbp,%rcx,4), %eax
    retq
lvl_subst_go__self:
    movl %edi, %eax
    retq
lvl_subst_go__succ:
    pushq %r13
    movl %edi, %r13d
    movl 8(%r15,%rdi,4), %edi
    callq lvl_subst_go
    cmpl 8(%r15,%r13,4), %eax
    je lvl_subst_go__succ_same
    movl %eax, %edi
    popq %r13
    jmp st_mk_lsucc
lvl_subst_go__succ_same:
    movl %r13d, %eax
    popq %r13
    retq
lvl_subst_go__bin:
    pushq %r13
    subq $16, %rsp
    movl %edi, %r13d
    movl 8(%r15,%rdi,4), %edi
    callq lvl_subst_go
    movl %eax, (%rsp)
    movl 12(%r15,%r13,4), %edi
    callq lvl_subst_go
    movl %eax, %esi
    movl (%rsp), %edi
    movzbl 0(%r15,%r13,4), %ecx
    cmpl 8(%r15,%r13,4), %edi
    jne lvl_subst_go__mk
    cmpl 12(%r15,%r13,4), %esi
    jne lvl_subst_go__mk
    movl %r13d, %eax
    addq $16, %rsp
    popq %r13
    retq
lvl_subst_go__mk:
    addq $16, %rsp
    popq %r13
    cmpl $18, %ecx
    jne lvl_subst_go__mkimax
    jmp st_mk_lmax
lvl_subst_go__mkimax:
    jmp st_mk_limax
.size lvl_subst_go, .-lvl_subst_go
