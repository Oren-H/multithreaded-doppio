# @function env_find_table

.text
.globl env_find_table
.type env_find_table, @function
env_find_table:
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je env_find_table__none
    movq 1248(%r14), %rcx
    leaq (%rcx,%rax,8), %rdx
    cmpb $4, 0(%rdx)
    jne env_find_table__none
    movl 40(%rdx), %eax
    testl %eax, %eax
    je env_find_table__none
    leaq (%rcx,%rax,8), %rax
    retq
env_find_table__none:
    xorl %eax, %eax
    xorl %edx, %edx
    xorl %ecx, %ecx
    retq
.size env_find_table, .-env_find_table
