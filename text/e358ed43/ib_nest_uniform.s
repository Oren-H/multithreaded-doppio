# @function ib_nest_uniform ib_pi_doms_occ

.text
.globl ib_nest_uniform
.type ib_nest_uniform, @function
ib_nest_uniform:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
ib_nest_uniform__loop:
    testq %r12, %r12
    je ib_nest_uniform__done
    movq 8(%rbx), %rdi
    movl 0(%rbx), %esi
    movl 4(%rbx), %edx
    leaq (%rdx,%rsi), %rcx
    movq %rdx, %r8
    movl 4(%rbp), %r9d
    callq ib_pi_doms_occ
    testl %eax, %eax
    jne cl_reject
    movq 16(%rbp), %rax
    leaq 4(%rax), %rdi
    movl 0(%rax), %edx
    movl 60(%rbx), %ecx
    leaq 16(%r15,%rcx,4), %rsi
    movq 8(%r15,%rcx,4), %r8
    cmpq %r8, %rdx
    cmovaq %r8, %rdx
    movl 4(%rbp), %ecx
    callq inst_lparams
    movq 8(%rbx), %rdi
    movl 0(%rbx), %esi
    movl 60(%rbx), %edx
    movl 4(%rbx), %ecx
    movl %eax, %r8d
    callq ib_nest_canon_crest
    testq %rax, %rax
    je cl_reject
    movq 8(%rbx), %rdi
    movl 0(%rbx), %esi
    xorl %edx, %edx
    xorl %ecx, %ecx
    movl %eax, %r8d
    callq ib_nest_occ
    testl %eax, %eax
    jne cl_reject
    addq $24, %rbp
    subq $1, %r12
    jmp ib_nest_uniform__loop
ib_nest_uniform__done:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_uniform, .-ib_nest_uniform

.globl ib_pi_doms_occ
.type ib_pi_doms_occ, @function
ib_pi_doms_occ:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, %r13
    movq %r8, 0(%rsp)
    movq %r9, 8(%rsp)
ib_pi_doms_occ__loop:
    movq 0(%rsp), %rax
    testq %rax, %rax
    je ib_pi_doms_occ__no
    movq 8(%rsp), %rax
    movzbl 0(%r15,%rax,4), %ecx
    cmpl $7, %ecx
    jne ib_pi_doms_occ__no
    movl 8(%r15,%rax,4), %ecx
    movq %rcx, 8(%rsp)
    movl 4(%r15,%rax,4), %r8d
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    movq %r13, %rcx
    callq ib_nest_occ
    testl %eax, %eax
    jne ib_pi_doms_occ__yes
    subq $1, 0(%rsp)
    jmp ib_pi_doms_occ__loop
ib_pi_doms_occ__no:
    xorl %eax, %eax
    jmp ib_pi_doms_occ__ret
ib_pi_doms_occ__yes:
    movl $1, %eax
ib_pi_doms_occ__ret:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_pi_doms_occ, .-ib_pi_doms_occ
