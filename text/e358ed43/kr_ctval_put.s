# @function kr_ctval_put

.text
.globl kr_ctval_put
.type kr_ctval_put, @function
kr_ctval_put:
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctval_put__fresh
    movl %esi, 28(%r15,%rdi,4)
    retq
kr_ctval_put__fresh:
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    callq kr_fresh
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctval_put__skip
    movl %esi, 28(%r15,%rdi,4)
kr_ctval_put__skip:
    retq
.size kr_ctval_put, .-kr_ctval_put
