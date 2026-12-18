# @function ib_iota_rec_of ib_pi_tele

.text
.globl ib_iota_rec_of
.type ib_iota_rec_of, @function
ib_iota_rec_of:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $40, %rsp
    movq 944(%r14), %rax
    movq %rax, 0(%rsp)
    movq %rdi, 8(%rsp)
    movl $56, %edi
    callq ib_alloc
    movq %rax, %rbx
    movq 8(%rsp), %rcx
    movl 28(%rcx), %r12d
    movl 24(%rcx), %r13d
    subq %r12, %r13
    jae ib_iota_rec_of__nidx
    xorl %r13d, %r13d
ib_iota_rec_of__nidx:
    movq %r12, 8(%rbx)
    movq %r12, %rdi
    movl 16(%rcx), %esi
    callq ib_strip_pis
    testq %rax, %rax
    je ib_iota_rec_of__none
    movq %rdx, 0(%rbx)
    leaq 1(%r13), %rdi
    movl %eax, %esi
    callq ib_strip_pis
    testq %rax, %rax
    je ib_iota_rec_of__none
    movq %rdx, 8(%rsp)
    movl %eax, %edi
    callq spine_len
    cmpb $1, (%r15,%rdx,4)
    jne ib_iota_rec_of__none
    leaq (%r12,%r13), %rax
    subq 8(%r15,%rdx,4), %rax
    jae ib_iota_rec_of__mot
    xorl %eax, %eax
ib_iota_rec_of__mot:
    movq 0(%rbx), %rdi
    movq %r12, %rsi
    movq %rax, %rdx
    callq ib_minors_from
    movq %rax, 16(%rbx)
    movq %rdx, 24(%rbx)
    movq 8(%rsp), %rcx
    movl (%rcx,%r13,4), %ebp
    movl %ebp, %edi
    callq spine_len
    cmpb $4, (%r15,%rdx,4)
    jne ib_iota_rec_of__none
    movl 12(%r15,%rdx,4), %ecx
    movq %rcx, 32(%rbx)
    movq %rax, 16(%rsp)
    leaq (,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 40(%rbx)
    movl %ebp, %edi
    movq %rax, %rsi
    movq 16(%rsp), %rdx
    callq spine_fill
    movq 16(%rsp), %rax
    subq %r13, %rax
    jae ib_iota_rec_of__np
    xorl %eax, %eax
ib_iota_rec_of__np:
    movq %rax, 48(%rbx)
    xorl %ebp, %ebp
ib_iota_rec_of__loop:
    cmpq 48(%rbx), %rbp
    jae ib_iota_rec_of__done
    movq 40(%rbx), %rcx
    movl (%rcx,%rbp,4), %esi
    movq %r13, %rdi
    callq ib_drop_vars
    movq 40(%rbx), %rcx
    movl %eax, (%rcx,%rbp,4)
    addq $1, %rbp
    jmp ib_iota_rec_of__loop
ib_iota_rec_of__done:
    movq %rbx, %rax
    jmp ib_iota_rec_of__ret
ib_iota_rec_of__none:
    movq 0(%rsp), %rax
    movq %rax, 944(%r14)
    xorl %eax, %eax
ib_iota_rec_of__ret:
    addq $40, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_iota_rec_of, .-ib_iota_rec_of

.globl ib_pi_tele
.type ib_pi_tele, @function
ib_pi_tele:
    xorl %eax, %eax
    movl %edi, %edx
ib_pi_tele__loop:
    cmpb $7, (%r15,%rdx,4)
    jne ib_pi_tele__done
    movl 8(%r15,%rdx,4), %edx
    addq $1, %rax
    jmp ib_pi_tele__loop
ib_pi_tele__done:
    retq
.size ib_pi_tele, .-ib_pi_tele
