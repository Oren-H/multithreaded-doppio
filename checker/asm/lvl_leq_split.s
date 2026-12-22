# @function lvl_leq_split lvl_pivot
.text
.globl lvl_leq_split
.type lvl_leq_split, @function
lvl_leq_split:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movl %ecx, %r12d
lvl_leq_split__top:
    movl %ebx, %edi
    movl %ebp, %esi
    xorl %edx, %edx
    movl $1048576, %ecx
    callq lvl_leq_core
    cmpl $1, %eax
    je lvl_leq_split__out
    ja cl_decline
    movl %ebx, %edi
    xorl %esi, %esi
    callq lvl_pivot
    testl %eax, %eax
    jne lvl_leq_split__do
    movl %ebp, %edi
    xorl %esi, %esi
    callq lvl_pivot
    testl %eax, %eax
    je lvl_leq_split__out
lvl_leq_split__do:
    subl $1, %r12d
    jb cl_decline
    movl %eax, %r13d
    movl 8(%r15,%r13,4), %eax
    movl %eax, (%rsp)
    callq st_mk_lzero
    movl %eax, 4(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebx, %ecx
    callq lvl_subst_m
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, 8(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebp, %ecx
    callq lvl_subst_m
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %esi
    movl 8(%rsp), %edi
    movl %r12d, %ecx
    callq lvl_leq_split
    testl %eax, %eax
    je lvl_leq_split__out
    movl %r13d, %edi
    callq st_mk_lsucc
    movl %eax, 4(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebx, %ecx
    callq lvl_subst_m
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, 8(%rsp)
    movq %rsp, %rdi
    leaq 4(%rsp), %rsi
    movl $1, %edx
    movl %ebp, %ecx
    callq lvl_subst_m
    movl %eax, %edi
    callq lvl_simplify
    movl %eax, %ebp
    movl 8(%rsp), %ebx
    jmp lvl_leq_split__top
lvl_leq_split__out:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size lvl_leq_split, .-lvl_leq_split
.globl lvl_pivot
.type lvl_pivot, @function
lvl_pivot:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
lvl_pivot__top:
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $18, %eax
    je lvl_pivot__max
    cmpl $19, %eax
    je lvl_pivot__imax
    cmpl $17, %eax
    je lvl_pivot__succ
    cmpl $20, %eax
    jne lvl_pivot__none
    testl %ebp, %ebp
    je lvl_pivot__none
    movl %ebx, %eax
    jmp lvl_pivot__out
lvl_pivot__succ:
    movl 8(%r15,%rbx,4), %ebx
    xorl %ebp, %ebp
    jmp lvl_pivot__top
lvl_pivot__max:
    movl 8(%r15,%rbx,4), %edi
    movl %ebp, %esi
    callq lvl_pivot
    testl %eax, %eax
    jne lvl_pivot__out
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_pivot__top
lvl_pivot__imax:
    movl 12(%r15,%rbx,4), %edi
    movl $1, %esi
    callq lvl_pivot
    testl %eax, %eax
    jne lvl_pivot__out
    movl 8(%r15,%rbx,4), %ebx
    jmp lvl_pivot__top
lvl_pivot__none:
    xorl %eax, %eax
lvl_pivot__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size lvl_pivot, .-lvl_pivot
