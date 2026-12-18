# @function env_install_block

.text
.globl env_install_block
.type env_install_block, @function
env_install_block:
    subq $8, %rsp
    testq %rsi, %rsi
    je env_install_block__done
    movq %rsi, %r9
    movq %rdi, %r10
    movq 1248(%r14), %r11
env_install_block__loop:
    leaq (%r11,%r10,8), %r8
    movl 8(%r8), %edi
    movl %r10d, 16(%r15,%rdi,4)
    callq env_lit_res
    movl 4(%r8), %eax
    addq %rax, %r10
    subq $1, %r9
    jne env_install_block__loop
env_install_block__done:
    addq $8, %rsp
    retq
.size env_install_block, .-env_install_block
