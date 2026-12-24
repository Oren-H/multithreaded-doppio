# @function lvl_nf lvl_nf_go lvl_nf_side lvl_nf_have lvl_nf_get lvl_nf_add lvl_nf_ins lvl_nf_below
.text
.globl lvl_nf
.type lvl_nf, @function
lvl_nf:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $241096, %rsp
    movq %rsp, %rbp
    movq $0, (%rbp)
    movq $0, 8(%rbp)
    movq $0, 16(%rbp)
    movq $0, 24(%rbp)
    movq $0, 32(%rbp)
    movq $0, 40(%rbp)
    movq $0, 48(%rbp)
    movq $0, 56(%rbp)
    movq $0, 64(%rbp)
    movq $0, 72(%rbp)
    movq $0, 80(%rbp)
    movq $0, 88(%rbp)
    movq $0, 96(%rbp)
    movq $0, 104(%rbp)
    movq $0, 112(%rbp)
    movq $0, 120(%rbp)
    movq $0, 128(%rbp)
    movq $0, 136(%rbp)
    movq $0, 144(%rbp)
    movq $0, 152(%rbp)
    movq $0, 160(%rbp)
    movq $0, 168(%rbp)
    movq $0, 176(%rbp)
    movq $0, 184(%rbp)
    movq $0, 192(%rbp)
    movq $0, 200(%rbp)
    movq $0, 208(%rbp)
    movq $0, 216(%rbp)
    movq $0, 224(%rbp)
    movq $0, 232(%rbp)
    movq $0, 240(%rbp)
    movq $0, 248(%rbp)
    movq $0, 256(%rbp)
    movq $0, 264(%rbp)
    movq $0, 272(%rbp)
    movq $0, 280(%rbp)
    movl $1000, 288(%rbp)
    movl $1000, 292(%rbp)
    movl $0, 296(%rbp)
    movl %esi, 300(%rbp)
    leaq 241056(%rbp), %rax
    movq %rax, 304(%rbp)
    leaq 33096(%rbp), %r12
    movl $4194304, %r13d
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf__none
    movq %rax, 312(%rbp)
    movq %rdx, 320(%rbp)
    movl 300(%rbp), %edi
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf__none
    movq %rax, %rbx
    movq %rdx, %r12
    movq 312(%rbp), %rdi
    movq 320(%rbp), %rsi
    movq %rbx, %rdx
    movq %r12, %rcx
    callq lvl_nf_below
    testl %eax, %eax
    je lvl_nf__none
    movl %eax, 300(%rbp)
    movq %rbx, %rdi
    movq %r12, %rsi
    movq 312(%rbp), %rdx
    movq 320(%rbp), %rcx
    callq lvl_nf_below
    testl %eax, %eax
    je lvl_nf__none
    movl 300(%rbp), %ecx
    leal 1(%rcx,%rax,2), %eax
lvl_nf__out:
    addq $241096, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
lvl_nf__none:
    xorl %eax, %eax
    jmp lvl_nf__out
.size lvl_nf, .-lvl_nf
.globl lvl_nf_go
.type lvl_nf_go, @function
lvl_nf_go:
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $16, %eax
    jne lvl_nf_go__some
    movq %r12, %rax
    movq %r12, %rdx
    retq
lvl_nf_go__some:
    callq lvl_nf_get
    testq %rax, %rax
    je lvl_nf_go__make
    retq
lvl_nf_go__make:
    subl $1, 292(%rbp)
    jb lvl_nf_go__no
    pushq %rbx
    subq $64, %rsp
    movl %edi, %ebx
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $18, %eax
    je lvl_nf_go__max
    cmpl $19, %eax
    je lvl_nf_go__imax
    cmpl $20, %eax
    je lvl_nf_go__param
    cmpl $17, %eax
    jne lvl_nf_go__fail
    movl 8(%r15,%rbx,4), %edi
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %r12, %rcx
    movabsq $4294967296, %r9
lvl_nf_go__s_copy:
    cmpq 304(%rbp), %rcx
    ja lvl_nf_go__fail
    cmpq %rdx, %rax
    je lvl_nf_go__s_one
    movq (%rax), %r8
    movq %r8, (%rcx)
    movq 8(%rax), %r8
    movq %r8, 8(%rcx)
    movq 16(%rax), %r8
    movq %r8, 16(%rcx)
    movq 24(%rax), %r8
    movq %r8, 24(%rcx)
    movq 32(%rax), %r8
    addq %r9, %r8
    movq %r8, 32(%rcx)
    addq $40, %rax
    addq $40, %rcx
    jmp lvl_nf_go__s_copy
lvl_nf_go__s_one:
    movq $0, (%rcx)
    movq $0, 8(%rcx)
    movq $0, 16(%rcx)
    movq $0, 24(%rcx)
    movq %r9, 32(%rcx)
    movq %r12, %rdi
    movq %rcx, %rsi
    callq lvl_nf_ins
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, %rdx
    movq %r12, %rax
    movq %rdx, %r12
    jmp lvl_nf_go__keep
lvl_nf_go__param:
    movl 296(%rbp), %ecx
    cmpl $256, %ecx
    jae lvl_nf_go__fail
    addl $1, 296(%rbp)
    movl %ecx, %eax
    shrl $6, %eax
    movl $1, %edx
    shlq %cl, %rdx
    cmpq 304(%rbp), %r12
    ja lvl_nf_go__fail
    movq $0, (%r12)
    movq $0, 8(%r12)
    movq $0, 16(%r12)
    movq $0, 24(%r12)
    movq %rdx, (%r12,%rax,8)
    addl $1, %ecx
    movq %rcx, 32(%r12)
    movq %r12, %rax
    leaq 40(%r12), %rdx
    movq %rdx, %r12
    jmp lvl_nf_go__keep
lvl_nf_go__max:
    movl %ebx, (%rsp)
lvl_nf_go__m_first:
    movl (%rsp), %edi
    callq lvl_nf_side
    movl %edx, (%rsp)
    movl %eax, %edi
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf_go__fail
    movl (%rsp), %edi
    cmpb $18, 0(%r15,%rdi,4)
    je lvl_nf_go__m_first
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf_go__fail
    movl %ebx, (%rsp)
    movq %r12, 8(%rsp)
lvl_nf_go__m_second:
    movl (%rsp), %edi
    callq lvl_nf_side
    movl %edx, (%rsp)
    movl %eax, %edi
    callq lvl_nf_have
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %r12, %rdi
    movq 8(%rsp), %rsi
    movq %rdx, %rcx
    movq %rax, %rdx
    leaq 0(%rbp), %r8
    callq lvl_nf_add
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, 8(%rsp)
    movl (%rsp), %edi
    cmpb $18, 0(%r15,%rdi,4)
    je lvl_nf_go__m_second
    callq lvl_nf_have
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %r12, %rdi
    movq 8(%rsp), %rsi
    movq %rdx, %rcx
    movq %rax, %rdx
    leaq 0(%rbp), %r8
    callq lvl_nf_add
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, %rdx
    movq %r12, %rax
    movq %rdx, %r12
    jmp lvl_nf_go__keep
lvl_nf_go__imax:
    movl 12(%r15,%rbx,4), %edi
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, (%rsp)
    movq %rdx, 8(%rsp)
    cmpq %rdx, %rax
    je lvl_nf_go__keep
    movl 8(%r15,%rbx,4), %edi
    callq lvl_nf_go
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, 16(%rsp)
    movq %rdx, 24(%rsp)
    cmpq %rdx, %rax
    je lvl_nf_go__i_right
    cmpq %rax, (%rsp)
    je lvl_nf_go__i_right
    movq %r12, 32(%rsp)
    movq (%rsp), %rax
    movq %rax, 40(%rsp)
lvl_nf_go__i_cond:
    movq 32(%rsp), %rsi
    cmpq 304(%rbp), %rsi
    ja lvl_nf_go__fail
    movq 40(%rsp), %rax
    cmpq 8(%rsp), %rax
    je lvl_nf_go__i_conds
    movq (%rax), %r8
    movq %r8, (%rsi)
    movq 8(%rax), %r8
    movq %r8, 8(%rsi)
    movq 16(%rax), %r8
    movq %r8, 16(%rsi)
    movq 24(%rax), %r8
    movq %r8, 24(%rsi)
    movq $0, 32(%rsi)
    addq $40, 40(%rsp)
    movq %r12, %rdi
    callq lvl_nf_ins
    movq %rax, 32(%rsp)
    testq %rax, %rax
    jne lvl_nf_go__i_cond
    jmp lvl_nf_go__fail
lvl_nf_go__i_conds:
    movq %rsi, 48(%rsp)
    movq (%rsp), %rax
    movq %rsi, %rcx
lvl_nf_go__i_copy:
    cmpq 304(%rbp), %rcx
    ja lvl_nf_go__fail
    cmpq 8(%rsp), %rax
    je lvl_nf_go__i_copied
    movq (%rax), %r8
    movq %r8, (%rcx)
    movq 8(%rax), %r8
    movq %r8, 8(%rcx)
    movq 16(%rax), %r8
    movq %r8, 16(%rcx)
    movq 24(%rax), %r8
    movq %r8, 24(%rcx)
    movq 32(%rax), %r8
    movq %r8, 32(%rcx)
    addq $40, %rax
    addq $40, %rcx
    jmp lvl_nf_go__i_copy
lvl_nf_go__i_copied:
    movq %rcx, 40(%rsp)
lvl_nf_go__i_each:
    movq 48(%rsp), %rdi
    movq 40(%rsp), %rsi
    movq 16(%rsp), %rdx
    movq 24(%rsp), %rcx
    movq %r12, %r8
    callq lvl_nf_add
    testq %rax, %rax
    je lvl_nf_go__fail
    movq %rax, 40(%rsp)
    addq $40, %r12
    cmpq 32(%rsp), %r12
    jne lvl_nf_go__i_each
    movq %rax, %rdx
    movq 48(%rsp), %rax
    movq %rdx, %r12
    jmp lvl_nf_go__keep
lvl_nf_go__i_right:
    movq (%rsp), %rax
    movq 8(%rsp), %rdx
lvl_nf_go__keep:
    subl $1, 288(%rbp)
    jb lvl_nf_go__fail
    movabsq $11400714819323198485, %r10
    movq %rbx, %rcx
    imulq %r10, %rcx
    shrq $53, %rcx
lvl_nf_go__k_probe:
    movl %ecx, %r8d
    shrl $6, %r8d
    movl $1, %r9d
    shlq %cl, %r9
    testq %r9, 32(%rbp,%r8,8)
    je lvl_nf_go__k_put
    addl $1, %ecx
    andl $2047, %ecx
    jmp lvl_nf_go__k_probe
lvl_nf_go__k_put:
    orq %r9, 32(%rbp,%r8,8)
    shll $4, %ecx
    leaq 328(%rbp,%rcx), %rcx
    movl %ebx, (%rcx)
    movq %rax, %r8
    subq %rbp, %r8
    movl %r8d, 8(%rcx)
    movq %rdx, %r8
    subq %rbp, %r8
    movl %r8d, 12(%rcx)
    addl $1, 292(%rbp)
    addq $64, %rsp
    popq %rbx
    retq
lvl_nf_go__fail:
    addq $64, %rsp
    popq %rbx
lvl_nf_go__no:
    xorl %eax, %eax
    retq
.size lvl_nf_go, .-lvl_nf_go
.globl lvl_nf_side
.type lvl_nf_side, @function
lvl_nf_side:
    movl 8(%r15,%rdi,4), %eax
    movl 12(%r15,%rdi,4), %edx
    cmpb $18, 0(%r15,%rdx,4)
    je lvl_nf_side__ret
    cmpb $18, 0(%r15,%rax,4)
    jne lvl_nf_side__ret
    movl %eax, %ecx
    movl %edx, %eax
    movl %ecx, %edx
lvl_nf_side__ret:
    retq
.size lvl_nf_side, .-lvl_nf_side
.globl lvl_nf_have
.type lvl_nf_have, @function
lvl_nf_have:
    cmpb $16, 0(%r15,%rdi,4)
    jne lvl_nf_get
    movq %r12, %rax
    movq %r12, %rdx
    retq
.size lvl_nf_have, .-lvl_nf_have
.globl lvl_nf_get
.type lvl_nf_get, @function
lvl_nf_get:
    movabsq $11400714819323198485, %r10
    movq %rdi, %rcx
    imulq %r10, %rcx
    shrq $53, %rcx
lvl_nf_get__probe:
    movl %ecx, %eax
    shrl $6, %eax
    movl $1, %edx
    shlq %cl, %rdx
    testq %rdx, 32(%rbp,%rax,8)
    je lvl_nf_get__miss
    movl %ecx, %eax
    shll $4, %eax
    leaq 328(%rbp,%rax), %rax
    cmpl %edi, (%rax)
    je lvl_nf_get__hit
    addl $1, %ecx
    andl $2047, %ecx
    jmp lvl_nf_get__probe
lvl_nf_get__hit:
    movl 12(%rax), %edx
    addq %rbp, %rdx
    movl 8(%rax), %eax
    addq %rbp, %rax
    retq
lvl_nf_get__miss:
    xorl %eax, %eax
    retq
.size lvl_nf_get, .-lvl_nf_get
.globl lvl_nf_add
.type lvl_nf_add, @function
lvl_nf_add:
    pushq %rbx
    subq $32, %rsp
    movq %rdi, (%rsp)
    movq %rdx, 8(%rsp)
    movq %rcx, 16(%rsp)
    movq %r8, %rbx
    movq %rsi, %rax
lvl_nf_add__next:
    cmpq 304(%rbp), %rax
    ja lvl_nf_add__no
    movq 8(%rsp), %rdx
    cmpq 16(%rsp), %rdx
    je lvl_nf_add__out
    addq $40, 8(%rsp)
    movq %rax, %rsi
    movq (%rdx), %r8
    orq (%rbx), %r8
    movq %r8, (%rsi)
    movq 8(%rdx), %r8
    orq 8(%rbx), %r8
    movq %r8, 8(%rsi)
    movq 16(%rdx), %r8
    orq 16(%rbx), %r8
    movq %r8, 16(%rsi)
    movq 24(%rdx), %r8
    orq 24(%rbx), %r8
    movq %r8, 24(%rsi)
    movq 32(%rdx), %r8
    movq %r8, 32(%rsi)
    movq (%rsp), %rdi
    callq lvl_nf_ins
    testq %rax, %rax
    jne lvl_nf_add__next
lvl_nf_add__no:
    xorl %eax, %eax
lvl_nf_add__out:
    addq $32, %rsp
    popq %rbx
    retq
.size lvl_nf_add, .-lvl_nf_add
.globl lvl_nf_ins
.type lvl_nf_ins, @function
lvl_nf_ins:
    pushq %rbx
    movq (%rsi), %r8
    notq %r8
    movq 8(%rsi), %r9
    notq %r9
    movq 16(%rsi), %r10
    notq %r10
    movq 24(%rsi), %r11
    notq %r11
    movl 32(%rsi), %ebx
    movq %rdi, %rax
lvl_nf_ins__one:
    cmpq %rsi, %rax
    je lvl_nf_ins__two
    subq $1, %r13
    jb lvl_nf_ins__no
    testq %r8, (%rax)
    jne lvl_nf_ins__one_n
    testq %r9, 8(%rax)
    jne lvl_nf_ins__one_n
    testq %r10, 16(%rax)
    jne lvl_nf_ins__one_n
    testq %r11, 24(%rax)
    jne lvl_nf_ins__one_n
    movl 36(%rsi), %edx
    cmpl %ebx, 32(%rax)
    je lvl_nf_ins__one_k
    testl %ebx, %ebx
    jne lvl_nf_ins__one_n
    subl $1, %edx
lvl_nf_ins__one_k:
    cmpl 36(%rax), %edx
    jbe lvl_nf_ins__drop
lvl_nf_ins__one_n:
    addq $40, %rax
    jmp lvl_nf_ins__one
lvl_nf_ins__drop:
    movq %rsi, %rax
    popq %rbx
    retq
lvl_nf_ins__two:
    movq (%rsi), %r8
    movq 8(%rsi), %r9
    movq 16(%rsi), %r10
    movq 24(%rsi), %r11
    movq %rdi, %rax
    movq %rdi, %rcx
lvl_nf_ins__old:
    cmpq %rsi, %rax
    je lvl_nf_ins__last
    subq $1, %r13
    jb lvl_nf_ins__no
    movq (%rax), %rdx
    notq %rdx
    testq %r8, %rdx
    jne lvl_nf_ins__stay
    movq 8(%rax), %rdx
    notq %rdx
    testq %r9, %rdx
    jne lvl_nf_ins__stay
    movq 16(%rax), %rdx
    notq %rdx
    testq %r10, %rdx
    jne lvl_nf_ins__stay
    movq 24(%rax), %rdx
    notq %rdx
    testq %r11, %rdx
    jne lvl_nf_ins__stay
    movl 36(%rax), %edx
    cmpl %ebx, 32(%rax)
    je lvl_nf_ins__old_k
    cmpl $0, 32(%rax)
    jne lvl_nf_ins__stay
    subl $1, %edx
lvl_nf_ins__old_k:
    cmpl 36(%rsi), %edx
    jbe lvl_nf_ins__gone
lvl_nf_ins__stay:
    cmpq %rcx, %rax
    je lvl_nf_ins__same
    movq (%rax), %rdx
    movq %rdx, (%rcx)
    movq 8(%rax), %rdx
    movq %rdx, 8(%rcx)
    movq 16(%rax), %rdx
    movq %rdx, 16(%rcx)
    movq 24(%rax), %rdx
    movq %rdx, 24(%rcx)
    movq 32(%rax), %rdx
    movq %rdx, 32(%rcx)
lvl_nf_ins__same:
    addq $40, %rcx
lvl_nf_ins__gone:
    addq $40, %rax
    jmp lvl_nf_ins__old
lvl_nf_ins__last:
    cmpq %rcx, %rsi
    je lvl_nf_ins__in
    movq (%rsi), %rdx
    movq %rdx, (%rcx)
    movq 8(%rsi), %rdx
    movq %rdx, 8(%rcx)
    movq 16(%rsi), %rdx
    movq %rdx, 16(%rcx)
    movq 24(%rsi), %rdx
    movq %rdx, 24(%rcx)
    movq 32(%rsi), %rdx
    movq %rdx, 32(%rcx)
lvl_nf_ins__in:
    leaq 40(%rcx), %rax
    popq %rbx
    retq
lvl_nf_ins__no:
    xorl %eax, %eax
    popq %rbx
    retq
.size lvl_nf_ins, .-lvl_nf_ins
.globl lvl_nf_below
.type lvl_nf_below, @function
lvl_nf_below:
    pushq %rbx
lvl_nf_below__p:
    cmpq %rsi, %rdi
    je lvl_nf_below__yes
    movq (%rdi), %r8
    notq %r8
    movq 8(%rdi), %r9
    notq %r9
    movq 16(%rdi), %r10
    notq %r10
    movq 24(%rdi), %r11
    notq %r11
    movq %rdx, %rax
lvl_nf_below__q:
    cmpq %rcx, %rax
    je lvl_nf_below__no
    subq $1, %r13
    jb lvl_nf_below__out_of
    testq %r8, (%rax)
    jne lvl_nf_below__n
    testq %r9, 8(%rax)
    jne lvl_nf_below__n
    testq %r10, 16(%rax)
    jne lvl_nf_below__n
    testq %r11, 24(%rax)
    jne lvl_nf_below__n
    movl 32(%rdi), %ebx
    cmpl %ebx, 32(%rax)
    je lvl_nf_below__k
    testl %ebx, %ebx
    jne lvl_nf_below__n
    movl 36(%rdi), %ebx
    subl $1, %ebx
    cmpl 36(%rax), %ebx
    jbe lvl_nf_below__found
    jmp lvl_nf_below__n
lvl_nf_below__k:
    movl 36(%rdi), %ebx
    cmpl 36(%rax), %ebx
    jbe lvl_nf_below__found
lvl_nf_below__n:
    addq $40, %rax
    jmp lvl_nf_below__q
lvl_nf_below__found:
    addq $40, %rdi
    jmp lvl_nf_below__p
lvl_nf_below__yes:
    movl $2, %eax
    popq %rbx
    retq
lvl_nf_below__no:
    movl $1, %eax
    popq %rbx
    retq
lvl_nf_below__out_of:
    xorl %eax, %eax
    popq %rbx
    retq
.size lvl_nf_below, .-lvl_nf_below
