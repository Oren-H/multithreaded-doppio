# @function lvl_leq lvl_leq_core

.text
.globl lvl_leq
.type lvl_leq, @function
lvl_leq:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %esi, %ebp
    callq lvl_simplify
    movl %eax, %ebx
    movl %ebp, %edi
    callq lvl_simplify
    movl %eax, %esi
    movl %ebx, %edi
    xorl %edx, %edx
    movl $10000, %ecx
    addq $8, %rsp
    popq %rbp
    popq %rbx
    jmp lvl_leq_core
.size lvl_leq, .-lvl_leq
.globl lvl_leq_core
.type lvl_leq_core, @function
lvl_leq_core:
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
    movl %ecx, %r13d
lvl_leq_core__top:
    testl %r13d, %r13d
    je lvl_leq_core__none
    subl $1, %r13d
    cmpb $16, 0(%r15,%rbx,4)
    jne lvl_leq_core__c2
    testq %r12, %r12
    jns lvl_leq_core__true
lvl_leq_core__c2:
    cmpb $16, 0(%r15,%rbp,4)
    jne lvl_leq_core__rest
    testq %r12, %r12
    js lvl_leq_core__false
lvl_leq_core__rest:
    movzbl 0(%r15,%rbx,4), %eax
    movzbl 0(%r15,%rbp,4), %ecx
    cmpl $20, %eax
    jne lvl_leq_core__a3
    cmpl $20, %ecx
    jne lvl_leq_core__a2
    movl 8(%r15,%rbx,4), %edx
    cmpl 8(%r15,%rbp,4), %edx
    jne lvl_leq_core__false
    testq %r12, %r12
    jns lvl_leq_core__true
    jmp lvl_leq_core__false
lvl_leq_core__a2:
    cmpl $16, %ecx
    je lvl_leq_core__false
    jmp lvl_leq_core__a4
lvl_leq_core__a3:
    cmpl $16, %eax
    jne lvl_leq_core__a4
    cmpl $20, %ecx
    jne lvl_leq_core__a4
    testq %r12, %r12
    jns lvl_leq_core__true
    jmp lvl_leq_core__false
lvl_leq_core__a4:
    cmpl $17, %eax
    jne lvl_leq_core__a5
    movl 8(%r15,%rbx,4), %ebx
    subq $1, %r12
    jmp lvl_leq_core__top
lvl_leq_core__a5:
    cmpl $17, %ecx
    jne lvl_leq_core__a6
    movl 8(%r15,%rbp,4), %ebp
    addq $1, %r12
    jmp lvl_leq_core__top
lvl_leq_core__a6:
    cmpl $18, %eax
    jne lvl_leq_core__a7
    movl 8(%r15,%rbx,4), %edi
    movl %ebp, %esi
    movq %r12, %rdx
    movl %r13d, %ecx
    callq lvl_leq_core
    cmpl $1, %eax
    jne lvl_leq_core__out
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_leq_core__top
lvl_leq_core__a7:
    cmpl $18, %ecx
    jne lvl_leq_core__a9
    cmpl $19, %eax
    je lvl_leq_core__a9
    movl %ebx, %edi
    movl 8(%r15,%rbp,4), %esi
    movq %r12, %rdx
    movl %r13d, %ecx
    callq lvl_leq_core
    testl %eax, %eax
    jne lvl_leq_core__out
    movl 12(%r15,%rbp,4), %ebp
    jmp lvl_leq_core__top
lvl_leq_core__a9:
    cmpl $19, %eax
    jne lvl_leq_core__r1
    cmpl $19, %ecx
    jne lvl_leq_core__r1
    movq 8(%r15,%rbx,4), %rdx
    cmpq 8(%r15,%rbp,4), %rdx
    jne lvl_leq_core__r1
    testq %r12, %r12
    jns lvl_leq_core__true
lvl_leq_core__r1:
    cmpl $19, %eax
    jne lvl_leq_core__r2
    movl 12(%r15,%rbx,4), %edx
    cmpb $20, 0(%r15,%rdx,4)
    je lvl_leq_core__bycases
lvl_leq_core__r2:
    cmpl $19, %ecx
    jne lvl_leq_core__r3
    movl 12(%r15,%rbp,4), %edx
    cmpb $20, 0(%r15,%rdx,4)
    je lvl_leq_core__bycases
lvl_leq_core__r3:
    cmpl $19, %eax
    jne lvl_leq_core__r5
    movl 12(%r15,%rbx,4), %edx
    movzbl 0(%r15,%rdx,4), %esi
    cmpl $19, %esi
    je lvl_leq_core__r3do
    cmpl $18, %esi
    je lvl_leq_core__r4do
lvl_leq_core__r5:
    cmpl $19, %ecx
    jne lvl_leq_core__none
    movl 12(%r15,%rbp,4), %edx
    movzbl 0(%r15,%rdx,4), %esi
    cmpl $19, %esi
    je lvl_leq_core__r5do
    cmpl $18, %esi
    je lvl_leq_core__r6do
    jmp lvl_leq_core__none
lvl_leq_core__r3do:
    movl %edx, 8(%rsp)
    movl 8(%r15,%rbx,4), %edi
    movl 12(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, %edi
    movl 8(%rsp), %esi
    callq st_mk_lmax
    movl %eax, %ebx
    jmp lvl_leq_core__top
lvl_leq_core__r4do:
    movl %edx, 8(%rsp)
    movl 8(%r15,%rbx,4), %edi
    movl 8(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, 16(%rsp)
    movl 8(%rsp), %edx
    movl 8(%r15,%rbx,4), %edi
    movl 12(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, %esi
    movl 16(%rsp), %edi
    callq st_mk_lmax
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %ebx
    jmp lvl_leq_core__top
lvl_leq_core__r5do:
    movl %edx, 8(%rsp)
    movl 8(%r15,%rbp,4), %edi
    movl 12(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, %edi
    movl 8(%rsp), %esi
    callq st_mk_lmax
    movl %eax, %ebp
    jmp lvl_leq_core__top
lvl_leq_core__r6do:
    movl %edx, 8(%rsp)
    movl 8(%r15,%rbp,4), %edi
    movl 8(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, 16(%rsp)
    movl 8(%rsp), %edx
    movl 8(%r15,%rbp,4), %edi
    movl 12(%r15,%rdx,4), %esi
    callq st_mk_limax
    movl %eax, %esi
    movl 16(%rsp), %edi
    callq st_mk_lmax
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %ebp
    jmp lvl_leq_core__top
lvl_leq_core__bycases:
    movl %edx, 16(%rsp)
    movl 8(%r15,%rdx,4), %eax
    movl %eax, (%rsp)
    callq st_mk_lzero
    movl %eax, 4(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebx, %ecx
    callq lvl_subst
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, 8(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebp, %ecx
    callq lvl_subst
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %esi
    movl 8(%rsp), %edi
    movq %r12, %rdx
    movl %r13d, %ecx
    callq lvl_leq_core
    cmpl $1, %eax
    jne lvl_leq_core__out
    movl 16(%rsp), %edi
    callq st_mk_lsucc
    movl %eax, 4(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebx, %ecx
    callq lvl_subst
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, 8(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebp, %ecx
    callq lvl_subst
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %ebp
    movl 8(%rsp), %ebx
    jmp lvl_leq_core__top
lvl_leq_core__true:
    movl $1, %eax
    jmp lvl_leq_core__out
lvl_leq_core__false:
    xorl %eax, %eax
    jmp lvl_leq_core__out
lvl_leq_core__none:
    movl $2, %eax
lvl_leq_core__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size lvl_leq_core, .-lvl_leq_core
