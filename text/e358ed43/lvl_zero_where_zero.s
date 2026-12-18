# @function lvl_zero_where_zero lvl_zww_all lvl_zww_has

.text
.globl lvl_zero_where_zero
.type lvl_zero_where_zero, @function
lvl_zero_where_zero:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    callq lvl_zeroness
    testl %eax, %eax
    je lvl_zero_where_zero__one
    movl %ebp, %edi
    movl %ebx, %esi
    addq $8, %rsp
    popq %rbp
    popq %rbx
    jmp lvl_zww_all
lvl_zero_where_zero__one:
    movl $1, %eax
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size lvl_zero_where_zero, .-lvl_zero_where_zero
.globl lvl_zww_all
.type lvl_zww_all, @function
lvl_zww_all:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
lvl_zww_all__loop:
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $18, %eax
    je lvl_zww_all__max
    cmpl $19, %eax
    je lvl_zww_all__imax
    cmpl $20, %eax
    je lvl_zww_all__param
    cmpl $16, %eax
    je lvl_zww_all__true
    cmpl $17, %eax
    je lvl_zww_all__false
    jmp cl_exhausted
lvl_zww_all__imax:
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zww_all__loop
lvl_zww_all__max:
    movl 8(%r15,%rbx,4), %edi
    movl %ebp, %esi
    callq lvl_zww_all
    testl %eax, %eax
    je lvl_zww_all__out
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zww_all__loop
lvl_zww_all__param:
    movl %ebp, %edi
    movl %ebx, %esi
    callq lvl_zww_has
    jmp lvl_zww_all__out
lvl_zww_all__true:
    movl $1, %eax
    jmp lvl_zww_all__out
lvl_zww_all__false:
    xorl %eax, %eax
lvl_zww_all__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size lvl_zww_all, .-lvl_zww_all
.globl lvl_zww_has
.type lvl_zww_has, @function
lvl_zww_has:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
lvl_zww_has__loop:
    movzbl 0(%r15,%rbx,4), %eax
    cmpl $18, %eax
    je lvl_zww_has__max
    cmpl $19, %eax
    je lvl_zww_has__imax
    cmpl $20, %eax
    je lvl_zww_has__param
    cmpl $16, %eax
    jne cl_exhausted
    xorl %eax, %eax
    jmp lvl_zww_has__out
lvl_zww_has__imax:
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zww_has__loop
lvl_zww_has__max:
    movl 8(%r15,%rbx,4), %edi
    movl %ebp, %esi
    callq lvl_zww_has
    testl %eax, %eax
    jne lvl_zww_has__out
    movl 12(%r15,%rbx,4), %ebx
    jmp lvl_zww_has__loop
lvl_zww_has__param:
    xorl %eax, %eax
    cmpl %ebx, %ebp
    sete %al
lvl_zww_has__out:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size lvl_zww_has, .-lvl_zww_has
