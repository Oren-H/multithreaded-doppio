# @function ib_check_sum_ctor

.text
.globl ib_check_sum_ctor
.type ib_check_sum_ctor, @function
ib_check_sum_ctor:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $56, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movq %rdx, %r12
    movq %rcx, 0(%rsp)
    movl 12(%rbx), %r13d
    movl 0(%r12), %edi
    movq 16(%r12), %rsi
    movl 4(%r12), %edx
    xorl %ecx, %ecx
    callq check_constant_val
    movl 8(%r12), %edi
    addq %r13, %rdi
    movl 4(%r12), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je cl_decline
    movl %eax, %r9d
    movl 0(%rbp), %edi
    movq 32(%rbx), %rsi
    movq %r13, %rdx
    movl 8(%r12), %ecx
    movl 12(%rbp), %r8d
    callq ib_struct_ctor_resid
    testl %eax, %eax
    je cl_reject
    movq %r13, %rdi
    movl 4(%r12), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_decline
    movq %rax, 32(%rsp)
    movq %rdx, 8(%rsp)
    movq %r13, %rdi
    movl 4(%rbp), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_decline
    movq %rdx, %rsi
    movq 8(%rsp), %rdi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq ib_check_struct_doms
    testl %eax, %eax
    je cl_decline
    movl 8(%r12), %edi
    movq 32(%rsp), %rsi
    movq %r13, %rdx
    callq ib_open_pis
    testq %rax, %rax
    je cl_decline
    movq %rax, 32(%rsp)
    movq %rdx, 16(%rsp)
    movq 32(%rbx), %rdi
    callq ib_param_levels
    movl 0(%rbp), %edi
    movl %eax, %esi
    callq st_mk_const
    movq %rax, 40(%rsp)
    movq 32(%rsp), %rdi
    callq spine_len
    cmpl 40(%rsp), %edx
    jne cl_decline
    movl 12(%rbp), %ecx
    addq %r13, %rcx
    cmpq %rcx, %rax
    jne cl_decline
    leaq 0(,%rax,4), %rdi
    callq ib_alloc
    movq %rax, 24(%rsp)
    movq 32(%rsp), %rdi
    movq %rax, %rsi
    movl 12(%rbp), %edx
    addq %r13, %rdx
    callq spine_fill
    movq 24(%rsp), %rsi
    movq 8(%rsp), %rdi
    xorl %ecx, %ecx
ib_check_sum_ctor__pins:
    cmpq %r13, %rcx
    je ib_check_sum_ctor__pins_done
    movl (%rsi,%rcx,4), %eax
    cmpl (%rdi,%rcx,4), %eax
    jne cl_decline
    incq %rcx
    jmp ib_check_sum_ctor__pins
ib_check_sum_ctor__pins_done:
    movl 20(%rbx), %eax
    movq %rax, 48(%rsp)
    xorl %ebx, %ebx
ib_check_sum_ctor__doms:
    movl 8(%r12), %eax
    cmpq %rax, %rbx
    je ib_check_sum_ctor__doms_done
    movq 16(%rsp), %rax
    movl (%rax,%rbx,4), %eax
    movl 12(%r15,%rax,4), %edi
    callq consts_resolve
    testl %eax, %eax
    je cl_decline
    incq %rbx
    jmp ib_check_sum_ctor__doms
ib_check_sum_ctor__doms_done:
    xorl %ebx, %ebx
ib_check_sum_ctor__idx:
    movl 12(%rbp), %eax
    cmpq %rax, %rbx
    je ib_check_sum_ctor__idx_done
    movq 24(%rsp), %rax
    leaq (%rax,%r13,4), %rax
    movl (%rax,%rbx,4), %edi
    callq consts_resolve
    testl %eax, %eax
    je cl_reject
    incq %rbx
    jmp ib_check_sum_ctor__idx
ib_check_sum_ctor__idx_done:
    movq 16(%rsp), %rdi
    movl 8(%r12), %esi
    movq %r13, %rdx
    movl 48(%rsp), %ecx
    movl 12(%rbp), %r8d
    shlq $32, %r8
    orq 0(%rsp), %r8
    movq 24(%rsp), %r9
    leaq (%r9,%r13,4), %r9
    callq ib_field_sorts
    addq $56, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_check_sum_ctor, .-ib_check_sum_ctor
