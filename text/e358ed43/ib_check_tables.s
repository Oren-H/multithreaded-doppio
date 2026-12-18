# @function ib_check_tables

.text
.globl ib_check_tables
.type ib_check_tables, @function
ib_check_tables:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %rbx
    movq 0(%rbx), %rbp
    xorl %r12d, %r12d
ib_check_tables__tab:
    movl 0(%rbp), %eax
    cmpq %rax, %r12
    je ib_check_tables__done
    movq 8(%rbx,%r12,8), %r13
    testq %r13, %r13
    je ib_check_tables__next
    movq $0, 0(%rsp)
ib_check_tables__body:
    movq 0(%rsp), %rax
    movl 4(%r13), %ecx
    cmpq %rcx, %rax
    je ib_check_tables__found
    movl 16(%r13,%rax,4), %esi
    movq %rsi, 16(%rsp)
    movl 0(%r15,%rsi,4), %eax
    xorl %ecx, %ecx
    testl $256, %eax
    sete %cl
    movq %rcx, 8(%rsp)
    movq 32(%rbp), %rdi
    callq all_lparams_defined
    andl %eax, 8(%rsp)
    movq 16(%rsp), %rdi
    callq consts_resolve
    andl %eax, 8(%rsp)
    movq 16(%rsp), %rdx
    movl 0(%r15,%rdx,4), %eax
    andl $4294901760, %eax
    cmpl $4294901760, %eax
    je ib_check_tables__sat
    shrl $16, %eax
    movl 8(%r13), %ecx
    addq $1, %rcx
    cmpq %rcx, %rax
    ja ib_check_tables__fail
    jmp ib_check_tables__bound
ib_check_tables__sat:
    movl 8(%r13), %edi
    addq $1, %rdi
    movq %rdi, %rax
    shrq $32, %rax
    jne ib_check_tables__bound
    movl $-1, %esi
    callq has_loose_bvar_in
    testl %eax, %eax
    jne ib_check_tables__fail
ib_check_tables__bound:
    cmpl $0, 8(%rsp)
    je ib_check_tables__fail
    addq $1, 0(%rsp)
    jmp ib_check_tables__body
ib_check_tables__found:
    imulq $40, %r12, %rax
    addq 48(%rbp), %rax
    movl 0(%rax), %edi
    movq %rdi, 16(%rsp)
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    movq 16(%rsp), %rdi
    callq env_find_table
    testq %rax, %rax
    jne cl_reject
ib_check_tables__next:
    addq $1, %r12
    jmp ib_check_tables__tab
ib_check_tables__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_check_tables__fail:
    jmp cl_exhausted
.size ib_check_tables, .-ib_check_tables
