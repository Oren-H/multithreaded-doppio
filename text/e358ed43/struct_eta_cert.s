# @function struct_eta_cert

.text
.globl struct_eta_cert
.type struct_eta_cert, @function
struct_eta_cert:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    callq spine_len
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $4, %ecx
    jne struct_eta_cert__false
    movl 8(%r15,%rdx,4), %r13d
    movq %rax, 0(%rsp)
    movl %r13d, %edi
    callq env_find
    testq %rax, %rax
    je struct_eta_cert__false
    cmpb $5, 0(%rax)
    jne struct_eta_cert__false
    movl 24(%rax), %ecx
    movl 28(%rax), %esi
    addq %rsi, %rcx
    movq 0(%rsp), %rdx
    cmpq %rcx, %rdx
    je struct_eta_cert__full
    ja struct_eta_cert__false
    subq %rdx, %rcx
    movq %rcx, 0(%rsp)
    movl 20(%rax), %edi
    callq env_find_table
    testq %rax, %rax
    je struct_eta_cert__false
    testl $65536, 0(%rdx)
    je struct_eta_cert__false
    cmpl 0(%rax), %r13d
    jne struct_eta_cert__false
    movl %ebp, %edx
struct_eta_cert__hd:
    movzbl 0(%r15,%rdx,4), %ecx
    cmpl $5, %ecx
    jne struct_eta_cert__hd_end
    movl 4(%r15,%rdx,4), %edx
    jmp struct_eta_cert__hd
struct_eta_cert__hd_end:
    cmpl $6, %ecx
    je struct_eta_cert__false
    cmpl $8, %ecx
    je struct_eta_cert__false
    cmpl $1, %ecx
    je struct_eta_cert__false
    movl %ebx, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %r13d
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq infer
    movl %eax, %edi
    movl %r13d, %esi
    movq %r12, %rdx
    callq defeq
    testl %eax, %eax
    je struct_eta_cert__false
    movl %ebx, %edi
    movl %ebp, %esi
    movl %r13d, %edx
    movq 0(%rsp), %rcx
    movq %r12, %r8
    callq struct_eta_expand
    jmp struct_eta_cert__out
struct_eta_cert__full:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq struct_eta_full
    jmp struct_eta_cert__out
struct_eta_cert__false:
    xorl %eax, %eax
struct_eta_cert__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size struct_eta_cert, .-struct_eta_cert
