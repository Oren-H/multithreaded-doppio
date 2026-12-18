# @function ib_check_ind_decl

.text
.globl ib_check_ind_decl
.type ib_check_ind_decl, @function
ib_check_ind_decl:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq 936(%r14), %rax
    movq %rax, 944(%r14)
    movl %edi, %eax
    imulq $4, %rax, %rax
    movq 1080(%r14), %rcx
    leaq (%rcx,%rax,8), %r12
    movq 24(%r12), %rdi
    movq (%r12), %rsi
    shrq $32, %rsi
    callq ib_params_ok
    testl %eax, %eax
    je cl_reject
    movq 24(%r12), %rdi
    movq (%r12), %rsi
    shrq $32, %rsi
    callq ib_read_block
    movq %rax, %rbx
    movq %rax, %rdi
    callq ib_check_block
    movq %rax, %rbp
    movq 536(%r14), %r12
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq ib_install
    movq %r12, %rdi
    movq 536(%r14), %rsi
    subq %r12, %rsi
    movq %rax, %r12
    callq ib_block_reads
    testl %eax, %eax
    je cl_reject
    movq %rbx, %rdi
    movq %rbp, %rsi
    movq %r12, %rdx
    callq ib_install_prefix
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_ind_decl, .-ib_check_ind_decl
