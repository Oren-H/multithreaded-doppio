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
    leaq (%r13,%r12,4), %r12
    movl $2, %ebx
drv_fold__loop:
    cmpq %r12, %r13
    je drv_fold__done
    movl (%r13), %edi
    cmpq 1088(%r14), %rdi
    jae cl_exhausted
    movl $-1, 3744(%r14)
    movq $0, 3832(%r14)
    movq $0, 3824(%r14)
    movq %rbx, %rax
    shlq $32, %rax
    orq %rax, %rdi
    callq decl_step
    cmpl $2147483648, 3860(%r14)
    jae cl_exhausted
    addl $1, 3860(%r14)
    movl $0, 3856(%r14)
    movl (%r13), %eax
    shlq $5, %rax
    addq 1080(%r14), %rax
    movzbl (%rax), %ecx
    subl $2, %ecx
    cmpl $2, %ecx
    ja drv_fold__kept
    movl 16(%rax), %edx
    cmpl %edx, %ebx
    cmovbl %edx, %ebx
    movl 20(%rax), %edx
    cmpl %edx, %ebx
    cmovbl %edx, %ebx
drv_fold__kept:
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
    addq $4, %r13
    jmp drv_fold__loop
drv_fold__done:
    popq %r13
    popq %r12
    popq %rbx
    retq
.size drv_fold, .-drv_fold
