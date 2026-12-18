# @function defeq defeq_e defeq_body defeq_lazy defeq_ctor_target defeq_ctor_against

.text
.globl defeq
.type defeq, @function
defeq:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $1, 64(%r14)
    jb cl_exhausted
    cmpl %esi, %edi
    je defeq__refl
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    callq pm_get
    testl %eax, %eax
    jne defeq__hit
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq defeq_body
    movl %eax, %r13d
    movl %ebx, %edi
    movl %ebp, %esi
    movl %r13d, %edx
    callq pm_put
    movl %r13d, %eax
    jmp defeq__ret
defeq__hit:
    subl $1, %eax
defeq__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq__refl:
    movl $1, %eax
    retq
.size defeq, .-defeq

.globl defeq_e
.type defeq_e, @function
defeq_e:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $1, 64(%r14)
    jb cl_exhausted
    pushq %rbx
    movzbl 1240(%r14), %ebx
    movb $1, 1240(%r14)
    callq defeq
    movb %bl, 1240(%r14)
    popq %rbx
    retq
.size defeq_e, .-defeq_e

.globl defeq_body
.type defeq_body, @function
defeq_body:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    cmpl %esi, %edi
    je defeq_body__refl
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movq %rdx, %r12
    cmpb $0, 1240(%r14)
    jne defeq_body__t1
    testl $256, 0(%r15,%rbx,4)
    jne defeq_body__second
defeq_body__t1:
    movl %ebp, %edi
    callq defeq_ctor_target
    testl %eax, %eax
    je defeq_body__second
    movl %eax, %r13d
    movl %ebx, %edi
    movq %r12, %rsi
    callq whnf
    movl %r13d, %edi
    movl %eax, %esi
    movl %eax, %r13d
    callq defeq_ctor_against
    cmpl $2, %eax
    je defeq_body__lazy
    testl %eax, %eax
    je defeq_body__ret
    movl %r13d, %ebx
    jmp defeq_body__lazy
defeq_body__second:
    cmpb $0, 1240(%r14)
    jne defeq_body__t2
    testl $256, 0(%r15,%rbp,4)
    jne defeq_body__lazy
defeq_body__t2:
    movl %ebx, %edi
    callq defeq_ctor_target
    testl %eax, %eax
    je defeq_body__lazy
    movl %eax, %r13d
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    movl %r13d, %edi
    movl %eax, %esi
    movl %eax, %r13d
    callq defeq_ctor_against
    cmpl $2, %eax
    je defeq_body__lazy
    testl %eax, %eax
    je defeq_body__ret
    movl %r13d, %ebp
defeq_body__lazy:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq defeq_lazy
defeq_body__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_body__refl:
    movl $1, %eax
    retq
.size defeq_body, .-defeq_body

.globl defeq_lazy
.type defeq_lazy, @function
defeq_lazy:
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
    callq quick_defeq
    cmpl $2, %eax
    jne defeq_lazy__ret
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq prop_irrel
    testl %eax, %eax
    jne defeq_lazy__true
    movl %ebx, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq whnf_core
    movl %eax, %ebx
    movl %ebp, %edi
    movl $1, %esi
    movq %r12, %rdx
    callq whnf_core
    movl %eax, %ebp
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq quick_defeq
    cmpl $2, %eax
    jne defeq_lazy__ret
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq lazy_delta
    cmpl $2, %eax
    jne defeq_lazy__ret
    movl %edx, %ebx
    shrq $32, %rdx
    movl %edx, %ebp
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq defeq_proj_pair
    testl %eax, %eax
    jne defeq_lazy__true
    movl %ebx, %edi
    callq spine_len
    xorl %r13d, %r13d
    cmpb $11, 0(%r15,%rdx,4)
    jne defeq_lazy__pb
    movl $1, %r13d
defeq_lazy__pb:
    movl %ebp, %edi
    callq spine_len
    cmpb $11, 0(%r15,%rdx,4)
    je defeq_lazy__full
    testl %r13d, %r13d
    je defeq_lazy__stuck
defeq_lazy__full:
    movl %ebx, %edi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    movl %eax, %r13d
    movl %ebp, %edi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %ebx, %r13d
    jne defeq_lazy__restart
    cmpl %ebp, %eax
    je defeq_lazy__stuck
defeq_lazy__restart:
    movl %r13d, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp defeq_lazy__ret
defeq_lazy__stuck:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    callq defeq_stuck
    jmp defeq_lazy__ret
defeq_lazy__true:
    movl $1, %eax
defeq_lazy__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size defeq_lazy, .-defeq_lazy

.globl defeq_ctor_target
.type defeq_ctor_target, @function
defeq_ctor_target:
    testl $256, 0(%r15,%rdi,4)
    jne defeq_ctor_target__none0
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    callq spine_len
    cmpb $4, 0(%r15,%rdx,4)
    jne defeq_ctor_target__none
    movq %rax, %rbx
    movl 8(%r15,%rdx,4), %ebp
    movl %ebp, %edi
    callq env_find
    testq %rax, %rax
    je defeq_ctor_target__none
    cmpb $5, 0(%rax)
    jne defeq_ctor_target__none
    movl 20(%rax), %edi
    cmpl 8204(%r14), %edi
    je defeq_ctor_target__none
    movl 24(%rax), %ecx
    movl 28(%rax), %edx
    addq %rdx, %rcx
    cmpq %rcx, %rbx
    jne defeq_ctor_target__none
    callq env_find
    testq %rax, %rax
    je defeq_ctor_target__none
    cmpb $4, 0(%rax)
    jne defeq_ctor_target__none
    movl 0(%rax), %ecx
    testl $131072, %ecx
    je defeq_ctor_target__none
    testl $65536, %ecx
    jne defeq_ctor_target__none
    movl %ebp, %eax
    jmp defeq_ctor_target__ret
defeq_ctor_target__none:
    xorl %eax, %eax
defeq_ctor_target__ret:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
defeq_ctor_target__none0:
    xorl %eax, %eax
    retq
.size defeq_ctor_target, .-defeq_ctor_target

.globl defeq_ctor_against
.type defeq_ctor_against, @function
defeq_ctor_against:
    pushq %rbx
    movl %edi, %ebx
    movl %esi, %edi
    callq spine_len
    cmpb $4, 0(%r15,%rdx,4)
    jne defeq_ctor_against__none
    movl 8(%r15,%rdx,4), %edi
    cmpl %ebx, %edi
    je defeq_ctor_against__true
    callq env_find
    testq %rax, %rax
    je defeq_ctor_against__none
    cmpb $5, 0(%rax)
    jne defeq_ctor_against__none
    xorl %eax, %eax
    popq %rbx
    retq
defeq_ctor_against__true:
    movl $1, %eax
    popq %rbx
    retq
defeq_ctor_against__none:
    movl $2, %eax
    popq %rbx
    retq
.size defeq_ctor_against, .-defeq_ctor_against
