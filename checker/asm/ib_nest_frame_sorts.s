# @function ib_nest_frame_sorts

.text
.globl ib_nest_frame_sorts
.type ib_nest_frame_sorts, @function
ib_nest_frame_sorts:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl 56(%rdi), %eax
    movq %rax, 0(%rsp)
    movq 0(%rdx), %rax
    movq %rax, 8(%rsp)
    leaq 8(%rdx), %rbx
    movq %rcx, %rbp
    movq %rsi, %r12
    xorl %r13d, %r13d
ib_nest_frame_sorts__loop:
    cmpq 8(%rsp), %r13
    jae ib_nest_frame_sorts__done
    movq %r13, %rax
    shlq $4, %rax
    movl 0(%rbp,%rax), %esi
    leaq (%r13,%r13,2), %rax
    movl 8(%rbx,%rax,8), %edi
    movq %r12, %rdx
    callq ib_open_pis
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, %rdi
    leaq (%r13,%r13,2), %rax
    movl 8(%rbx,%rax,8), %esi
    movq %r12, %rdx
    movq 0(%rsp), %rcx
    xorl %r8d, %r8d
    xorl %r9d, %r9d
    callq ib_field_sorts
    addq $1, %r13
    jmp ib_nest_frame_sorts__loop
ib_nest_frame_sorts__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_frame_sorts, .-ib_nest_frame_sorts
