# @function cap_flush

.text
.globl cap_flush
.type cap_flush, @function
cap_flush:
    subq $8, %rsp
    callq cap_bvar_sweep
    callq cap_rehash
    callq cap_promote
    callq cap_zero_side
    movq 72(%r14), %rax
    cmpq 2056(%r14), %rax
    ja cl_exhausted
    movq 152(%r14), %rax
    cmpq 2064(%r14), %rax
    ja cl_exhausted
    movq 216(%r14), %rax
    cmpq 2072(%r14), %rax
    ja cl_exhausted
    movq 280(%r14), %rax
    cmpq 2080(%r14), %rax
    ja cl_exhausted
    movq 344(%r14), %rax
    cmpq 2088(%r14), %rax
    ja cl_exhausted
    addq $8, %rsp
    retq
.size cap_flush, .-cap_flush
