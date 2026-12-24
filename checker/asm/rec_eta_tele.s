# @function rec_eta_tele
.text
.globl rec_eta_tele
.type rec_eta_tele, @function
rec_eta_tele:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    movq %rcx, %r13
    testq %r12, %r12
    je rec_eta_tele__base
    movl %ebp, %edi
    movq %r13, %rsi
    callq whnf
    cmpb $7, (%r15,%rax,4)
    jne rec_eta_tele__none
    movl %eax, %ebp
    movq %r13, %rdi
    movl 4(%r15,%rbp,4), %esi
    xorl %edx, %edx
    callq ctx_open
    movq %rax, 0(%rsp)
    movl 8(%r15,%rbp,4), %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movq %rax, 8(%rsp)
    movl %ebx, %edi
    movl 0(%rsp), %esi
    callq st_mk_app
    movl %eax, %edi
    movl 8(%rsp), %esi
    leaq -1(%r12), %rdx
    leaq 1(%r13), %rcx
    callq rec_eta_tele
    testq %rax, %rax
    je rec_eta_tele__ret
    movl %eax, %edi
    movq %r13, %rsi
    movl $1, %edx
    callq ctx_close
    movl 4(%r15,%rbp,4), %edi
    movl %eax, %esi
    callq st_mk_lam
    jmp rec_eta_tele__ret
rec_eta_tele__base:
    movl %ebx, %edi
    movq %r13, %rsi
    callq iota_rec_at
    testq %rax, %rax
    je rec_eta_tele__ret
    movl %eax, %ebx
    movl %eax, %edi
    xorl %esi, %esi
    movq %r13, %rdx
    callq infer
    movl %eax, %edi
    movl %ebp, %esi
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je rec_eta_tele__none
    movl %ebx, %eax
    jmp rec_eta_tele__ret
rec_eta_tele__none:
    xorl %eax, %eax
rec_eta_tele__ret:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size rec_eta_tele, .-rec_eta_tele
