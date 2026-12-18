# @function ib_gen_rec_check

.text
.globl ib_gen_rec_check
.type ib_gen_rec_check, @function
ib_gen_rec_check:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $88, %rsp
    movq %rdi, %rbx
    movq %r9, %rbp
    movl %esi, %eax
    movq %rax, 0(%rsp)
    movq %rdx, 8(%rsp)
    movq %rcx, 16(%rsp)
    movq %r8, 24(%rsp)
    movq %rbx, %rdi
    callq ib_target_pins
    movq %rbx, %rdi
    callq ib_class_stream_recs
    movl 0(%rbx), %eax
    testl %eax, %eax
    je cl_reject
    testl $1, 24(%rbx)
    je ib_gen_rec_check__formers
    movq 0(%rsp), %rsi
    movq 24(%rbp), %r12
    movl 4(%rbp), %r13d
ib_gen_rec_check__any:
    testq %r13, %r13
    je ib_gen_rec_check__guard
    cmpl $4294967295, 16(%r12)
    je ib_gen_rec_check__outside
    addq $64, %r12
    subq $1, %r13
    jmp ib_gen_rec_check__any
ib_gen_rec_check__outside:
    movl $1, %esi
ib_gen_rec_check__guard:
    movq %rbx, %rdi
    callq ib_large_elim_allowed
    testl %eax, %eax
    je cl_reject
ib_gen_rec_check__formers:
    movl 0(%rbx), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 32(%rsp)
    movq %rax, %rcx
    movq 48(%rbx), %r12
    movl 0(%rbx), %r13d
ib_gen_rec_check__ft:
    testq %r13, %r13
    je ib_gen_rec_check__nfs
    movl 4(%r12), %eax
    movl %eax, 0(%rcx)
    addq $40, %r12
    addq $4, %rcx
    subq $1, %r13
    jmp ib_gen_rec_check__ft
ib_gen_rec_check__nfs:
    movq %rbx, %rdi
    movq 32(%rsp), %rsi
    movq 16(%rsp), %rdx
    movq 24(%rsp), %rcx
    movq %rbp, %r8
    callq ib_classes_nfs
    movq %rax, 40(%rsp)
    movq %rbx, %rdi
    movq 32(%rsp), %rsi
    movq %rbp, %rdx
    movq 40(%rsp), %rcx
    movl 4(%rbp), %r8d
    callq ib_classes_ctors
    movq %rax, 48(%rsp)
    xorl %eax, %eax
    movq 8(%rbp), %r12
    movl 0(%rbp), %r13d
ib_gen_rec_check__mc:
    testq %r13, %r13
    je ib_gen_rec_check__cc0
    cmpl $1, 0(%r12)
    jne ib_gen_rec_check__mcn
    addq $1, %rax
ib_gen_rec_check__mcn:
    addq $24, %r12
    subq $1, %r13
    jmp ib_gen_rec_check__mc
ib_gen_rec_check__cc0:
    xorl %ecx, %ecx
    movq 48(%rsp), %r12
    movl 4(%rbp), %r13d
ib_gen_rec_check__cc:
    testq %r13, %r13
    je ib_gen_rec_check__ccd
    movq 0(%r12), %rdx
    addq 0(%rdx), %rcx
    addq $8, %r12
    subq $1, %r13
    jmp ib_gen_rec_check__cc
ib_gen_rec_check__ccd:
    cmpq %rcx, %rax
    jne cl_reject
    movl 4(%rbp), %edi
    shlq $2, %rdi
    callq ib_alloc
    movq %rax, 56(%rsp)
    xorl %r13d, %r13d
ib_gen_rec_check__fc:
    movl 4(%rbp), %eax
    cmpq %rax, %r13
    je ib_gen_rec_check__elim
    imulq $64, %r13, %rsi
    addq 40(%rsp), %rsi
    movq %rbx, %rdi
    callq ib_class_former_ty
    movq 56(%rsp), %rcx
    movl %eax, 0(%rcx,%r13,4)
    addq $1, %r13
    jmp ib_gen_rec_check__fc
ib_gen_rec_check__elim:
    testl $1, 24(%rbx)
    je ib_gen_rec_check__ez
    movl 16(%rbx), %edi
    callq st_mk_lparam
    jmp ib_gen_rec_check__ed
ib_gen_rec_check__ez:
    callq st_mk_lzero
ib_gen_rec_check__ed:
    movl %eax, %eax
    movq %rax, 64(%rsp)
    movl $64, %edi
    callq ib_alloc
    movq %rax, %r12
    movl 12(%rbx), %ecx
    movl %ecx, 0(%r12)
    movl 4(%rbp), %ecx
    movl %ecx, 4(%r12)
    movq 8(%rsp), %rcx
    movq %rcx, 8(%r12)
    movq 40(%rsp), %rcx
    movq %rcx, 16(%r12)
    movq 56(%rsp), %rcx
    movq %rcx, 24(%r12)
    movq %rbp, 32(%r12)
    movq 48(%rsp), %rcx
    movq %rcx, 40(%r12)
    movq 64(%rsp), %rcx
    movl %ecx, 48(%r12)
    movl $0, 52(%r12)
    movq $0, 56(%r12)
    movq %r12, %rdi
    callq ib_class_prefix_binders
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, %r13
    movl 12(%rbx), %eax
    movl 0(%rbp), %ecx
    addq %rcx, %rax
    movq %rax, 72(%rsp)
    movl $64, %edi
    callq ib_alloc
    movl 0(%r12), %ecx
    movl %ecx, 0(%rax)
    movl 4(%r12), %ecx
    movl %ecx, 4(%rax)
    movq 8(%r12), %rcx
    movq %rcx, 8(%rax)
    movq 16(%r12), %rcx
    movq %rcx, 16(%rax)
    movq 24(%r12), %rcx
    movq %rcx, 24(%rax)
    movq 32(%r12), %rcx
    movq %rcx, 32(%rax)
    movq 40(%r12), %rcx
    movq %rcx, 40(%rax)
    movl 48(%r12), %ecx
    movl %ecx, 48(%rax)
    movq 72(%rsp), %rcx
    movl %ecx, 52(%rax)
    movq %r13, 56(%rax)
    movq %rax, 72(%rsp)
    movq %rax, %rdi
    movq %rbx, %rsi
    callq ib_class_rec_tys_ok
    movq %rax, %r12
    movq 536(%r14), %rax
    movq %rax, 80(%rsp)
    movq %rbx, %rdi
    movq %r12, %rsi
    callq ib_class_fe_r
    movq %rax, %r13
    movq 72(%rsp), %rdi
    movq %rbx, %rsi
    movq %r12, %rdx
    movq %r13, %rcx
    callq ib_class_rules_ok
    movq %rax, %r12
    movq 80(%rsp), %rdi
    callq ovl_pop_to
    movq %r12, %rax
    addq $88, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_gen_rec_check, .-ib_gen_rec_check
