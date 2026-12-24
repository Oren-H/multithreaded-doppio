# @function wm_head
.text
.globl wm_head
.type wm_head, @function
wm_head:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $104, %rsp
    movq %rsp, %rbp
    movq %rsi, 0(%rbp)
    movq $8, 8(%rbp)
    movl $4, %eax
    cmpq %rax, %rdx
    cmovaq %rax, %rdx
    movq %rdx, 88(%rbp)
    movq $1, 3848(%r14)
    movq %rsi, %rdx
    xorl %esi, %esi
    callq whnf_core
    movl %eax, %ebx
    movl %eax, %r12d
    cmpb $6, (%r15,%rbx,4)
    jne wm_head__none
    testl $-65280, (%r15,%rbx,4)
    jne wm_head__none
    xorl %r13d, %r13d
wm_head__bind:
    movl 4(%r15,%r12,4), %edi
    movl %edi, 16(%rbp,%r13,4)
    movl 8(%r15,%r12,4), %r12d
    leaq 32(%rbp,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movq 0(%rbp), %rdi
    addq %r13, %rdi
    movl %eax, %esi
    movq %r13, %rdx
    callq ctx_open
    movl %eax, 32(%rbp,%r13,4)
    addq $1, %r13
    cmpb $6, (%r15,%r12,4)
    jne wm_head__body
    cmpq 88(%rbp), %r13
    jb wm_head__bind
wm_head__body:
    movq %r13, 80(%rbp)
    movl %r12d, %edi
    leaq 32(%rbp,%r13,4), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movl %eax, %r12d
wm_head__loop:
    cmpw $0, 2(%r15,%r12,4)
    jne wm_head__whole
    subq $1, 8(%rbp)
    jb wm_head__close
    movl %r12d, %eax
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    leaq 80(%rbp), %r13
wm_head__arg:
    cmpb $5, (%r15,%rax,4)
    jne wm_head__head
    cmpq $8, %rcx
    jae wm_head__close
    movzbl 1(%r15,%rax,4), %edx
    andl $1, %edx
    addq %rdx, %r8
    movl 8(%r15,%rax,4), %edx
    subq $4, %r13
    movl %edx, (%r13)
    movl 4(%r15,%rax,4), %eax
    addq $1, %rcx
    jmp wm_head__arg
wm_head__head:
    movq %r8, 88(%rbp)
    testq %rcx, %rcx
    je wm_head__close
    cmpb $4, (%r15,%rax,4)
    jne wm_head__close
    movl 8(%r15,%rax,4), %edx
    testb $24, 20(%r15,%rdx,4)
    jne wm_head__close
    movl 16(%r15,%rdx,4), %edx
    testl %edx, %edx
    je wm_head__close
    movq 1248(%r14), %r8
    leaq (%r8,%rdx,8), %r9
    cmpb $2, (%r9)
    jne wm_head__close
    movl 12(%r15,%rax,4), %r10d
    movl 12(%r9), %edx
    movl (%r8,%rdx,8), %edx
    cmpq %rdx, 8(%r15,%r10,4)
    jne wm_head__close
    movl %eax, %edi
    callq const_val_at
    cmpw $0, 2(%r15,%rax,4)
    jne wm_head__close
    movl %eax, %edi
    movq %r13, %rsi
    xorl %edx, %edx
    leaq 80(%rbp), %rcx
    subq %r13, %rcx
    shrq $2, %rcx
    subq 88(%rbp), %rcx
    callq mk_app_n
    movl %eax, %edi
    xorl %esi, %esi
    movq 0(%rbp), %rdx
    addq 80(%rbp), %rdx
    callq whnf_core
    cmpw $0, 2(%r15,%rax,4)
    jne wm_head__close
    movl %eax, %r12d
    movq 88(%rbp), %rcx
    leaq 80(%rbp), %r13
    shlq $2, %rcx
    subq %rcx, %r13
    movq %r13, %rsi
wm_head__take:
    leaq 80(%rbp), %rax
    cmpq %rax, %rsi
    je wm_head__put
    cmpb $6, (%r15,%r12,4)
    jne wm_head__put
    movl 8(%r15,%r12,4), %r12d
    addq $4, %rsi
    jmp wm_head__take
wm_head__put:
    movq %rsi, %rdx
    subq %r13, %rdx
    movq %rsi, %r13
    shrq $2, %rdx
    movl %r12d, %edi
    xorl %ecx, %ecx
    callq inst_rev_range_c
    movl %eax, %edi
    movq %r13, %rsi
    xorl %edx, %edx
    leaq 80(%rbp), %rcx
    subq %r13, %rcx
    shrq $2, %rcx
    callq mk_app_n
    movl %eax, %r12d
    jmp wm_head__loop
wm_head__close:
    movl %r12d, %edi
    movq 0(%rbp), %rsi
    movq 80(%rbp), %rdx
    callq ctx_close
    movq 80(%rbp), %r12
wm_head__lams:
    movl %eax, %esi
    movl 12(%rbp,%r12,4), %edi
    callq st_mk_lam
    subq $1, %r12
    jne wm_head__lams
    testl $-65280, (%r15,%rax,4)
    je wm_head__ret
wm_head__whole:
    movl %ebx, %eax
    jmp wm_head__ret
wm_head__none:
    xorl %eax, %eax
wm_head__ret:
    movq $0, 3848(%r14)
    addq $104, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size wm_head, .-wm_head
