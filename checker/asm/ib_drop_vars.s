# @function ib_drop_vars
.text
.globl ib_drop_vars
.type ib_drop_vars, @function
ib_drop_vars:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movl %esi, %ebp
ib_drop_vars__loop:
    testq %rbx, %rbx
    je ib_drop_vars__done
    callq st_mk_lzero
    movl %eax, %edi
    callq st_mk_sort
    movl %ebp, %edi
    movl %eax, %esi
    xorl %edx, %edx
    callq inst1_m
    movl %eax, %ebp
    subq $1, %rbx
    jmp ib_drop_vars__loop
ib_drop_vars__done:
    movl %ebp, %eax
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_drop_vars, .-ib_drop_vars
