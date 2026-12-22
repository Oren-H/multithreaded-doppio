# @function str_of_list_expand of_list_on
.text
.globl str_of_list_expand
.type str_of_list_expand, @function
str_of_list_expand:
    cmpb $10, 0(%r15,%rdi,4)
    jne str_of_list_expand__none
    cmpb $5, 0(%r15,%rsi,4)
    jne str_of_list_expand__none
    cmpl $0, 12(%r15,%rdi,4)
    jne str_of_list_expand__none
    movl 4(%r15,%rsi,4), %eax
    cmpb $4, 0(%r15,%rax,4)
    jne str_of_list_expand__none
    movl 8(%r15,%rax,4), %ecx
    cmpl 8260(%r14), %ecx
    jne str_of_list_expand__none
    movl 12(%r15,%rax,4), %ecx
    cmpq $0, 8(%r15,%rcx,4)
    jne str_of_list_expand__none
    pushq %rbx
    movl 8(%r15,%rdi,4), %ebx
    callq of_list_on
    testl %eax, %eax
    je str_of_list_expand__pop
    movq %rbx, %rdi
    popq %rbx
    jmp str_lit_to_ctor
str_of_list_expand__pop:
    popq %rbx
str_of_list_expand__none:
    xorl %eax, %eax
    retq
.size str_of_list_expand, .-str_of_list_expand
.globl of_list_on
.type of_list_on, @function
of_list_on:
    subq $8, %rsp
    callq str_table_ok
    testl %eax, %eax
    je of_list_on__out
    movl 8260(%r14), %edi
    movl $2, %esi
    movl 8496(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je of_list_on__out
    movl 8280(%r14), %edi
    movl $2, %esi
    movl 8492(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je of_list_on__out
    movl 8276(%r14), %edi
    xorl %esi, %esi
    movl 8484(%r14), %edx
    movl $1, %ecx
    callq nat_shape
of_list_on__out:
    addq $8, %rsp
    retq
.size of_list_on, .-of_list_on
