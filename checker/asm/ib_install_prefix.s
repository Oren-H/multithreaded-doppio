# @function ib_install_prefix

.text
.globl ib_install_prefix
.type ib_install_prefix, @function
ib_install_prefix:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rbx
    xorl %edi, %edi
    callq ovl_pop_to
    movq 1256(%r14), %rbp
    subq 1248(%r14), %rbp
    shrq $3, %rbp
    movq 0(%rbx), %r13
    leaq 8(%rbx), %r12
ib_install_prefix__make:
    testq %r13, %r13
    je ib_install_prefix__done
    movl $1, %edi
    movq %r12, %rsi
    callq ib_crec_make
    addq $64, %r12
    decq %r13
    jmp ib_install_prefix__make
ib_install_prefix__done:
    movq %rbp, %rdi
    movq 0(%rbx), %rsi
    callq env_install_block
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_install_prefix, .-ib_install_prefix
