# @function cl_reject

.text
.globl cl_reject
.type cl_reject, @function
cl_reject:
    movl $1, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
.size cl_reject, .-cl_reject
