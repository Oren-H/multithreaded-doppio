# @function drv_fold
.text
.globl drv_fold
.type drv_fold, @function
drv_fold:
    pushq %rbx
    pushq %r12
    pushq %r13
    movq 1200(%r14), %r12
    cmpq 1096(%r14), %r12
    ja cl_exhausted
    movq 1192(%r14), %r13
    xorl %ebx, %ebx
drv_fold__loop:
    cmpq %r12, %rbx
    jae drv_fold__done
    movl (%r13,%rbx,4), %edi
    cmpq 1088(%r14), %rdi
    jae cl_exhausted
    callq decl_step
    cmpq $0, 2184(%r14)
    je drv_fold__next
    movq 72(%r14), %rax
    cmpq 2056(%r14), %rax
    ja drv_fold__flush
    movq 152(%r14), %rax
    cmpq 2064(%r14), %rax
    jb drv_fold__flush
    movq 216(%r14), %rax
    cmpq 2072(%r14), %rax
    jb drv_fold__flush
    movq 280(%r14), %rax
    cmpq 2080(%r14), %rax
    jb drv_fold__flush
    movq 344(%r14), %rax
    cmpq 2088(%r14), %rax
    ja drv_fold__flush
    movq 584(%r14), %rax
    subq 576(%r14), %rax
    cmpq $4194304, %rax
    jb drv_fold__flush
    movq 1528(%r14), %rax
    subq 1520(%r14), %rax
    cmpq $2097152, %rax
    jb drv_fold__flush
    movq 1568(%r14), %rax
    subq 1560(%r14), %rax
    cmpq $4194304, %rax
    jae drv_fold__next
drv_fold__flush:
    callq cap_flush
drv_fold__next:
    addq $1, %rbx
    jmp drv_fold__loop
drv_fold__done:
    popq %r13
    popq %r12
    popq %rbx
    retq
.size drv_fold, .-drv_fold
