# @function env_install_opaque

.text
.globl env_install_opaque
.type env_install_opaque, @function
env_install_opaque:
    movl $1, %edx
    xorl %r8d, %r8d
    xorl %r9d, %r9d
    movl 16(%rdi), %ecx
    movq 1112(%r14), %rax
    movl 12(%rdi), %esi
    leaq (%rax,%rsi,8), %rsi
    movl 8(%rdi), %edi
    jmp env_install_cv
.size env_install_opaque, .-env_install_opaque
