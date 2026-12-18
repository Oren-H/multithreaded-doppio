# @function kr_ctty_put

.text
.globl kr_ctty_put
.type kr_ctty_put, @function
kr_ctty_put:
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctty_put__fresh
    movl %esi, 24(%r15,%rdi,4)
    retq
kr_ctty_put__fresh:
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    callq kr_fresh
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    jne kr_ctty_put__skip
    movl %esi, 24(%r15,%rdi,4)
kr_ctty_put__skip:
    retq
.size kr_ctty_put, .-kr_ctty_put
