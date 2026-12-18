# @function env_find

.text
.globl env_find
.type env_find, @function
env_find:
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je env_find__word0
    movq 1248(%r14), %rdx
    leaq (%rdx,%rax,8), %rax
    retq
env_find__word0:
    xorl %edx, %edx
    cmpq $0, 536(%r14)
    jne env_find__ovl
    retq
env_find__ovl:
    movq 1448(%r14), %rsi
    movl %edi, %ecx
    andl $2097151, %ecx
env_find__probe:
    movq (%rsi,%rcx,8), %r8
    testq %r8, %r8
    je env_find__none
    cmpl %edi, %r8d
    je env_find__hit
    addl $1, %ecx
    andl $2097151, %ecx
    subq $1, 64(%r14)
    jb cl_exhausted
    jmp env_find__probe
env_find__hit:
    shrq $32, %r8
    movq 1392(%r14), %rdx
    leaq (%rdx,%r8,8), %rax
    retq
env_find__none:
    retq
.size env_find, .-env_find
