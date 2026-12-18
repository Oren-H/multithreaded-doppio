# @function kr_fresh

.text
.globl kr_fresh
.type kr_fresh, @function
kr_fresh:
    cmpq $0, 536(%r14)
    jne kr_fresh__phase
    subq $8, %rsp
    callq res_walk
    addq $8, %rsp
    xorl $1, %eax
    retq
kr_fresh__phase:
    movl (%r15,%rdi,4), %eax
    shrl $10, %eax
    andl $1, %eax
    retq
.size kr_fresh, .-kr_fresh
