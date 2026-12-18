# @function env_install_defn

.text
.globl env_install_defn
.type env_install_defn, @function
env_install_defn:
    movzbl 1(%rdi), %edx
    movq 24(%rdi), %r9
    xorl %eax, %eax
    cmpl $2, %edx
    cmovneq %rax, %r9
    shll $8, %edx
    orl $2, %edx
    movl 16(%rdi), %ecx
    movl 20(%rdi), %r8d
    movq 1112(%r14), %rax
    movl 12(%rdi), %esi
    leaq (%rax,%rsi,8), %rsi
    movl 8(%rdi), %edi
    jmp env_install_cv
.size env_install_defn, .-env_install_defn
