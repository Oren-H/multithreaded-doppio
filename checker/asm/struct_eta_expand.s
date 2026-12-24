# @function struct_eta_expand
.text
.globl struct_eta_expand
.type struct_eta_expand, @function
struct_eta_expand:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movl %edx, %r12d
    movq %rcx, %r13
    movq %r8, 0(%rsp)
struct_eta_expand__loop:
    testq %r13, %r13
    je struct_eta_expand__full
    movzbl 0(%r15,%r12,4), %ecx
    cmpl $7, %ecx
    jne struct_eta_expand__false
    movq 0(%rsp), %rdi
    movl 4(%r15,%r12,4), %esi
    xorl %edx, %edx
    callq ctx_open
    movq %rax, 8(%rsp)
    movl 8(%r15,%r12,4), %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %r12d
    movl %ebx, %edi
    movq 8(%rsp), %rsi
    callq st_mk_app
    movl %eax, %ebx
    movl %ebp, %edi
    movq 8(%rsp), %rsi
    callq st_mk_app
    movl %eax, %ebp
    addq $1, 0(%rsp)
    subq $1, %r13
    jmp struct_eta_expand__loop
struct_eta_expand__full:
    movl %ebx, %edi
    movl %ebp, %esi
    movq 0(%rsp), %rdx
    callq struct_eta_full
    jmp struct_eta_expand__out
struct_eta_expand__false:
    xorl %eax, %eax
struct_eta_expand__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size struct_eta_expand, .-struct_eta_expand
