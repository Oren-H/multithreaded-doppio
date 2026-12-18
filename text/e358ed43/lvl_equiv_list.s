# @function lvl_equiv_list

.text
.globl lvl_equiv_list
.type lvl_equiv_list, @function
lvl_equiv_list:
    cmpl %esi, %edi
    je lvl_equiv_list__same
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq 8(%r15,%rdi,4), %r13
    movq 8(%r15,%rsi,4), %rax
    xorl %ecx, %ecx
    cmpq %r13, %rax
    sete %cl
    movl %ecx, (%rsp)
    cmovbq %rax, %r13
    leaq 16(%r15,%rdi,4), %rbx
    leaq 16(%r15,%rsi,4), %rbp
    xorl %r12d, %r12d
lvl_equiv_list__loop:
    cmpq %r13, %r12
    je lvl_equiv_list__end
    movl (%rbx,%r12,4), %edi
    movl (%rbp,%r12,4), %esi
    cmpl %esi, %edi
    je lvl_equiv_list__next
    callq lvl_equiv
    cmpl $1, %eax
    jne lvl_equiv_list__out
lvl_equiv_list__next:
    addq $1, %r12
    jmp lvl_equiv_list__loop
lvl_equiv_list__end:
    movl (%rsp), %eax
lvl_equiv_list__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
lvl_equiv_list__same:
    movl $1, %eax
    retq
.size lvl_equiv_list, .-lvl_equiv_list
