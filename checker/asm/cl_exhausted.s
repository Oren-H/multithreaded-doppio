# @function cl_exhausted
.text
.globl cl_exhausted
.type cl_exhausted, @function
cl_exhausted:
    cmpq $0, 57741312(%r14)
    jne cl_again
    jmp cl_leave
    movabsq $0, %rax
    retq
    retq
    retq
    retq
.size cl_exhausted, .-cl_exhausted
