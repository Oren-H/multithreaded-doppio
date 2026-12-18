# @function ensure_sort

.text
.globl ensure_sort
.type ensure_sort, @function
ensure_sort:
    subq $8, %rsp
    callq whnf
    addq $8, %rsp
    movl %eax, %eax
    cmpb $3, 0(%r15,%rax,4)
    jne cl_reject
    movl 8(%r15,%rax,4), %eax
    retq
.size ensure_sort, .-ensure_sort
