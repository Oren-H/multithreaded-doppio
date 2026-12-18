# @function ib_nest_holes

.text
.globl ib_nest_holes
.type ib_nest_holes, @function
ib_nest_holes:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movl 0(%rbx), %ebp
    leaq (,%rbp,4), %rdi
    callq ib_alloc
    movq %rax, %r13
    xorl %r12d, %r12d
ib_nest_holes__loop:
    cmpq %rbp, %r12
    jae ib_nest_holes__done
    movq 48(%rbx), %rax
    movl (%rax,%r12,4), %edx
    movq 32(%rbx), %rdi
    movl 4(%rbx), %esi
    callq ib_inst_pis_with
    testq %rax, %rax
    je ib_nest_holes__none
    movl %eax, %esi
    movl 4(%rbx), %edi
    addq %r12, %rdi
    callq st_mk_fvar
    movl %eax, (%r13,%r12,4)
    addq $1, %r12
    jmp ib_nest_holes__loop
ib_nest_holes__done:
    movq %r13, 72(%rbx)
    movl $1, %eax
    jmp ib_nest_holes__ret
ib_nest_holes__none:
    xorl %eax, %eax
ib_nest_holes__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_nest_holes, .-ib_nest_holes
