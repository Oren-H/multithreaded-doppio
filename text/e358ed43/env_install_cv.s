# @function env_install_cv

.text
.globl env_install_cv
.type env_install_cv, @function
env_install_cv:
    movl (%rsi), %r11d
    addq $2, %r11
    shrq %r11
    addq $6, %r11
    movq 1264(%r14), %r10
    movq 1256(%r14), %rax
    subq %rax, %r10
    shrq $3, %r10
    cmpq %r11, %r10
    jb cl_exhausted
    movq %r9, 24(%rax)
    movq $0, 32(%rax)
    movq $0, 40(%rax)
    movl %ecx, %ecx
    shlq $32, %r8
    orq %r8, %rcx
    movq %rcx, 16(%rax)
    movl %edx, %edx
    movq %r11, %rcx
    shlq $32, %rcx
    orq %rdx, %rcx
    movq %rcx, 0(%rax)
    movq %rax, %r10
    subq 1248(%r14), %r10
    shrq $3, %r10
    leaq 6(%r10), %rcx
    shlq $32, %rcx
    movl %edi, %edx
    orq %rdx, %rcx
    movq %rcx, 8(%rax)
    leaq (%rax,%r11,8), %rcx
    movq %rcx, 1256(%r14)
    movl %r10d, 16(%r15,%rdi,4)
    movl (%rsi), %r8d
    addq $1, %r8
    xorl %edx, %edx
env_install_cv__copy:
    movl (%rsi,%rdx,4), %ecx
    movl %ecx, 48(%rax,%rdx,4)
    addq $1, %rdx
    cmpq %r8, %rdx
    jne env_install_cv__copy
    testb $1, %dl
    je env_install_cv__lit
    movl $0, 48(%rax,%rdx,4)
env_install_cv__lit:
    jmp env_lit_res
.size env_install_cv, .-env_install_cv
