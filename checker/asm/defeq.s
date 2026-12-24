# @function defeq defeq_e defeq_body defeq_lazy defeq_ctor_target defeq_ctor_against defeq_ctor_target_fv
.text
.globl defeq
.type defeq, @function
defeq:
    subq $1, 64(%r14)
    jbe cl_exhausted
    cmpl %esi, %edi
    je defeq__refl
    movq %rsi, %r8
    shlq $32, %r8
    orq %rdi, %r8
    imulq $-1640531535, %r8, %rax
    shrq $27, %rax
    andq 592(%r14), %rax
    addq 896(%r14), %rax
    cmpq %r8, 0(%rax)
    jne defeq__way1
    movzbl 1240(%r14), %ecx
    cmpb %cl, 9(%rax)
    jne defeq__way1
    movzbl 8(%rax), %eax
    retq
defeq__way1:
    cmpq %r8, 16(%rax)
    jne defeq__mark
    movzbl 1240(%r14), %ecx
    cmpb %cl, 25(%rax)
    jne defeq__miss
    movzbl 24(%rax), %eax
    retq
defeq__mark:
    cmpq $-1, 16(%rax)
    je defeq__far
defeq__miss:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $40, %rsp
    movq %r8, 0(%rsp)
    movq %rax, 8(%rsp)
    testl $1024, 0(%r15,%rdi,4)
    jne defeq__ask
    testl $1024, 0(%r15,%rsi,4)
    jne defeq__ask
    cmpl $-1, 3744(%r14)
    jne defeq__mq
    callq defeq_body
defeq__after:
    movq 8(%rsp), %r10
    movq 0(%rsp), %r8
    movzbl 1240(%r14), %ecx
    shll $8, %ecx
    leal (%rax,%rcx), %edx
    movl 3860(%r14), %ecx
    cmpl %ecx, 28(%r10)
    je defeq__over
    movq 0(%r10), %r9
    movq 8(%r10), %r11
    movq %r9, 16(%r10)
    movq %r11, 24(%r10)
    movq %r8, 0(%r10)
    movl %edx, 8(%r10)
    movl %ecx, 12(%r10)
defeq__ret:
    addq $40, %rsp
    retq
defeq__over:
    callq pm_over
    jmp defeq__ret
defeq__far:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 1240(%r14), %ecx
    subq $8, %rsp
    callq pm_far
    addq $8, %rsp
    testl %ecx, %ecx
    je defeq__miss
    leal -1(%rcx), %eax
    retq
defeq__put:
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movl %eax, 24(%rsp)
    movl %eax, %edx
    callq pm_put
    movl 24(%rsp), %eax
    jmp defeq__ret
defeq__ask:
    movq %rdx, 16(%rsp)
    callq pm_get_l
    testl %eax, %eax
    jne defeq__hit_l
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movq 16(%rsp), %rdx
    cmpl $-1, 3744(%r14)
    jne defeq__mq
    callq defeq_body
    jmp defeq__put
defeq__hit_l:
    subl $1, %eax
    jmp defeq__ret
defeq__mq:
    movq %rdx, 16(%rsp)
    callq mq_move
    testq %rax, %rax
    jne defeq__mqlook
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movq 16(%rsp), %rdx
    callq defeq_body
defeq__mqafter:
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    testl $1024, 0(%r15,%rdi,4)
    jne defeq__put
    testl $1024, 0(%r15,%rsi,4)
    jne defeq__put
    jmp defeq__after
defeq__mqlook:
    movq %rax, 32(%rsp)
    movl %eax, %edi
    shrq $32, %rax
    movl %eax, %esi
    cmpl %esi, %edi
    je defeq__mqyes
    callq pm_get
    testl %eax, %eax
    jne defeq__mqhit
    movl 32(%rsp), %edi
    movl 36(%rsp), %esi
    testl $1024, 0(%r15,%rdi,4)
    jne defeq__mqask
    testl $1024, 0(%r15,%rsi,4)
    je defeq__mqnone
defeq__mqask:
    callq pm_get_l
    testl %eax, %eax
    jne defeq__mqhit
defeq__mqnone:
    movl 0(%rsp), %edi
    movl 4(%rsp), %esi
    movq 16(%rsp), %rdx
    movq $-1, 3824(%r14)
    callq defeq_body
    movq $0, 3824(%r14)
    movl %eax, 24(%rsp)
    movl 32(%rsp), %edi
    movl 36(%rsp), %esi
    movl %eax, %edx
    callq pm_put
    movl 24(%rsp), %eax
    jmp defeq__mqafter
defeq__mqyes:
    movl $2, %eax
defeq__mqhit:
    subl $1, %eax
    jmp defeq__mqafter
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
    jbe cl_exhausted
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
    cmpb $0, 1240(%r14)
    jne defeq_body__e_full
    testl $256, 0(%r15,%rdi,4)
    jne defeq_lazy
    testl $256, 0(%r15,%rsi,4)
    jne defeq_lazy
defeq_body__full:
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
    cmpl %ebp, %ebx
    jne defeq_body__lazy
defeq_body__one:
    movl $1, %eax
    jmp defeq_body__ret
defeq_body__second:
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
    cmpl %ebp, %ebx
    je defeq_body__one
defeq_body__lazy:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp defeq_lazy
defeq_body__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
defeq_body__e_full:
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
    movl %ebp, %edi
    callq defeq_ctor_target_fv
    testl %eax, %eax
    je defeq_body__e_second
    movl %eax, %r13d
    movl %ebx, %edi
    movq %r12, %rsi
    callq whnf
    movl %r13d, %edi
    movl %eax, %esi
    movl %eax, %r13d
    callq defeq_ctor_against
    cmpl $2, %eax
    je defeq_body__e_lazy
    testl %eax, %eax
    je defeq_body__e_ret
    movl %r13d, %ebx
    cmpl %ebp, %ebx
    jne defeq_body__e_lazy
defeq_body__e_one:
    movl $1, %eax
    jmp defeq_body__e_ret
defeq_body__e_second:
    movl %ebx, %edi
    callq defeq_ctor_target_fv
    testl %eax, %eax
    je defeq_body__e_lazy
    movl %eax, %r13d
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    movl %r13d, %edi
    movl %eax, %esi
    movl %eax, %r13d
    callq defeq_ctor_against
    cmpl $2, %eax
    je defeq_body__e_lazy
    testl %eax, %eax
    je defeq_body__e_ret
    movl %r13d, %ebp
    cmpl %ebp, %ebx
    je defeq_body__e_one
defeq_body__e_lazy:
    movl %ebx, %edi
    movl %ebp, %esi
    movq %r12, %rdx
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp defeq_lazy
defeq_body__e_ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
    retq
    retq
    retq
.size defeq_body, .-defeq_body

.globl defeq_lazy
.type defeq_lazy, @function
defeq_lazy:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    subq $32, %rsp
    movl %edi, %ebx
    movl %esi, (%rsp)
    movq %rdx, 8(%rsp)
    cmpb $5, 0(%r15,%rbx,4)
    jne defeq_lazy__q1
    cmpb $5, (%r15,%rsi,4)
    jne defeq_lazy__q1n
    cmpl %esi, %ebx
    jne defeq_lazy__s_q1n
defeq_lazy__q1:
    callq quick_defeq_ne
    cmpl $2, %eax
    jne defeq_lazy__ret
defeq_lazy__q1n:
    movl %ebx, %edi
    callq prop_pw
    cmpl $1, %eax
    je defeq_lazy__pi0
    movl %eax, 16(%rsp)
    movl (%rsp), %edi
    callq prop_pw
    cmpl $1, %eax
    je defeq_lazy__pi0
    cmpl $2, 16(%rsp)
    jne defeq_lazy__pis
    cmpl $2, %eax
    je defeq_lazy__true
defeq_lazy__pis:
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    callq proof_irrel
    testl %eax, %eax
    jne defeq_lazy__true
defeq_lazy__pi0:
    movl %ebx, %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne defeq_lazy__pz1_c
defeq_lazy__pz1_l:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    je defeq_lazy__pz1_l
    cmpb $4, 0(%r15,%rdx,4)
    jne defeq_lazy__pz1_c
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je defeq_lazy__pz1_c
    movq 1248(%r14), %r11
    cmpb $6, 0(%r11,%r10,8)
    je defeq_lazy__pz1_c
    movl %edx, %ecx
    movl (%rsp), %edx
    cmpb $5, (%r15,%rdx,4)
    je defeq_lazy__pz2i_l
defeq_lazy__pz2_c:
    movl (%rsp), %edi
    movl $1, %esi
    movq 8(%rsp), %rdx
    callq whnf_core
    movl %eax, (%rsp)
    cmpb $5, (%r15,%rbx,4)
    jne defeq_lazy__q2
    cmpb $5, (%r15,%rax,4)
    jne defeq_lazy__q2n
    cmpl %eax, %ebx
    jne defeq_lazy__q2n
defeq_lazy__q2:
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    callq quick_defeq
    cmpl $2, %eax
    jne defeq_lazy__ret
defeq_lazy__q2n:
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    jmp defeq_lazy__q2c
defeq_lazy__s_q1n:
    movl %ebx, %edi
defeq_lazy__s_ha:
    movl 4(%r15,%rdi,4), %edi
    cmpb $5, (%r15,%rdi,4)
    je defeq_lazy__s_ha
    movl %edi, 24(%rsp)
    callq prop_pw
    cmpl $1, %eax
    je defeq_lazy__s_pi0
    movl %eax, 16(%rsp)
    movl (%rsp), %edi
    callq prop_pw
    cmpl $1, %eax
    je defeq_lazy__s_pi0
    cmpl $2, 16(%rsp)
    jne defeq_lazy__s_pis
    cmpl $2, %eax
    je defeq_lazy__true
defeq_lazy__s_pis:
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    callq proof_irrel
    testl %eax, %eax
    jne defeq_lazy__true
defeq_lazy__s_pi0:
    movl 24(%rsp), %edx
    cmpb $4, (%r15,%rdx,4)
    jne defeq_lazy__s_pz1_c
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je defeq_lazy__s_pz1_c
    movq 1248(%r14), %r11
    cmpb $6, (%r11,%r10,8)
    je defeq_lazy__s_pz1_c
    movl %edx, %ecx
    movl (%rsp), %edx
defeq_lazy__pz2i_l:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, (%r15,%rdx,4)
    je defeq_lazy__pz2i_l
    cmpb $4, (%r15,%rdx,4)
    jne defeq_lazy__pz2_c
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je defeq_lazy__pz2_c
    movq 1248(%r14), %r11
    cmpb $4, (%r11,%r10,8)
    jae defeq_two_types
defeq_lazy__q2h:
    movl %edx, %r8d
defeq_lazy__q2c:
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    callq lazy_delta
    cmpl $2, %eax
    jne defeq_lazy__ret
    movl %edi, %ebx
    movl %edx, (%rsp)
    cmpb $11, (%r15,%rbx,4)
    jne defeq_lazy__np
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    callq defeq_proj_pair
    testl %eax, %eax
    jne defeq_lazy__true
    jmp defeq_lazy__full
defeq_lazy__np:
    cmpb $11, (%r15,%r8,4)
    je defeq_lazy__full
    cmpb $11, (%r15,%r9,4)
    jne defeq_lazy__stuck
defeq_lazy__full:
    movl %ebx, %edi
    xorl %esi, %esi
    movq 8(%rsp), %rdx
    callq whnf_core
    movl %eax, 16(%rsp)
    movl (%rsp), %edi
    xorl %esi, %esi
    movq 8(%rsp), %rdx
    callq whnf_core
    cmpl %ebx, 16(%rsp)
    jne defeq_lazy__restart
    cmpl (%rsp), %eax
    je defeq_lazy__stuck
defeq_lazy__restart:
    movl 16(%rsp), %edi
    movl %eax, %esi
    movq 8(%rsp), %rdx
    addq $32, %rsp
    popq %rbx
    jmp defeq
defeq_lazy__stuck:
    movl %ebx, %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    addq $32, %rsp
    popq %rbx
    jmp defeq_stuck
defeq_lazy__true:
    movl $1, %eax
defeq_lazy__ret:
    addq $32, %rsp
    popq %rbx
    retq
defeq_lazy__pz1_c:
    movl %ebx, %edi
    movl $1, %esi
    movq 8(%rsp), %rdx
    callq whnf_core
    movl %eax, %ebx
    xorl %ecx, %ecx
defeq_lazy__pz2:
    movl (%rsp), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne defeq_lazy__pz2_c
defeq_lazy__pz2_l:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    je defeq_lazy__pz2_l
    cmpb $4, 0(%r15,%rdx,4)
    jne defeq_lazy__pz2_c
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je defeq_lazy__pz2_c
    movq 1248(%r14), %r11
    cmpb $6, 0(%r11,%r10,8)
    je defeq_lazy__pz2_c
    cmpb $5, 0(%r15,%rbx,4)
    jne defeq_lazy__q2
    cmpl (%rsp), %ebx
    jne defeq_lazy__q2h
    jmp defeq_lazy__q2
defeq_lazy__s_pz1_c:
    movl %ebx, %edi
    movl $1, %esi
    movq 8(%rsp), %rdx
    callq whnf_core
    movl %eax, %ebx
    xorl %ecx, %ecx
defeq_lazy__s_pz2:
    movl (%rsp), %edx
defeq_lazy__s_pz2_l:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, (%r15,%rdx,4)
    je defeq_lazy__s_pz2_l
    cmpb $4, (%r15,%rdx,4)
    jne defeq_lazy__pz2_c
    movl 8(%r15,%rdx,4), %r8d
    movl 16(%r15,%r8,4), %r10d
    testl %r10d, %r10d
    je defeq_lazy__pz2_c
    movq 1248(%r14), %r11
    cmpb $6, (%r11,%r10,8)
    je defeq_lazy__pz2_c
    cmpb $5, (%r15,%rbx,4)
    jne defeq_lazy__q2
    cmpl (%rsp), %ebx
    jne defeq_lazy__q2h
    jmp defeq_lazy__q2
.size defeq_lazy, .-defeq_lazy

.globl defeq_ctor_target
.type defeq_ctor_target, @function
defeq_ctor_target:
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
.globl defeq_ctor_target_fv
.type defeq_ctor_target_fv, @function
defeq_ctor_target_fv:
    testl $256, (%r15,%rdi,4)
    je defeq_ctor_target
    xorl %eax, %eax
    retq
.size defeq_ctor_target_fv, .-defeq_ctor_target_fv
