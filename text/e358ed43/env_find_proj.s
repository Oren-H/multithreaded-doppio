# @function env_find_proj

.text
.globl env_find_proj
.type env_find_proj, @function
env_find_proj:
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je env_find_proj__none
    movq 1248(%r14), %rcx
    leaq (%rcx,%rax,8), %rdx
    cmpb $4, 0(%rdx)
    jne env_find_proj__none
    movl 40(%rdx), %eax
    testl %eax, %eax
    je env_find_proj__none
    leaq (%rcx,%rax,8), %rax
    movl 4(%rax), %r8d
    cmpq %r8, %rsi
    jae env_find_proj__none
    retq
env_find_proj__none:
    xorl %eax, %eax
    xorl %edx, %edx
    xorl %ecx, %ecx
    retq
.size env_find_proj, .-env_find_proj
