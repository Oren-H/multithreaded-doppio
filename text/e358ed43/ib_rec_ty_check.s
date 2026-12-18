# @function ib_rec_ty_check ib_stream_pre

.text
.globl ib_stream_pre
.type ib_stream_pre, @function
ib_stream_pre:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rbp, %rdi
    movq %r12, %rsi
    callq ib_stream_closed
    testl %eax, %eax
    je cl_reject
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq all_lparams_defined
    testl %eax, %eax
    je cl_reject
    movq %rbp, %rdi
    callq consts_resolve
    testl %eax, %eax
    je ib_stream_pre__unres
    popq %r12
    popq %rbp
    popq %rbx
    retq
ib_stream_pre__unres:
    movl 8288(%r14), %edi
    movq %rbp, %rsi
    callq ib_mentions_const
    testl %eax, %eax
    jne cl_decline
    jmp cl_reject
.size ib_stream_pre, .-ib_stream_pre

.globl ib_rec_ty_check
.type ib_rec_ty_check, @function
ib_rec_ty_check:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rsi, 16(%rsp)
    movq %rdx, %rbp
    movq %rcx, %r12
    movq %rdx, %rsi
    movq %rcx, %rdx
    callq ib_stream_pre
    movq %rbp, %rdi
    xorl %esi, %esi
    xorl %edx, %edx
    callq infer
    movq %rax, %rdi
    xorl %esi, %esi
    callq ensure_sort
    movq 16(%rsp), %rdi
    movq %rbp, %rsi
    xorl %edx, %edx
    callq ib_open_pis
    movq %rax, 0(%rsp)
    movq %rdx, %rbx
    movq 16(%rsp), %rdi
    movq %r12, %rsi
    xorl %edx, %edx
    callq ib_open_pis
    movq %rax, 8(%rsp)
    movq %rdx, %r12
    cmpq $0, 0(%rsp)
    je cl_reject
    testq %rax, %rax
    je cl_exhausted
    xorl %r13d, %r13d
    movq 16(%rsp), %rbp
    testq %rbp, %rbp
    je ib_rec_ty_check__body
ib_rec_ty_check__dom:
    movl (%rbx), %eax
    movl 12(%r15,%rax,4), %edi
    movl (%r12), %eax
    movl 12(%r15,%rax,4), %esi
    movq %r13, %rdx
    callq defeq
    testl %eax, %eax
    je cl_reject
    addq $4, %rbx
    addq $4, %r12
    incq %r13
    decq %rbp
    jne ib_rec_ty_check__dom
ib_rec_ty_check__body:
    movq 0(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 16(%rsp), %rdx
    callq defeq
    testl %eax, %eax
    je cl_reject
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_rec_ty_check, .-ib_rec_ty_check
