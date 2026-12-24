# @function names_pass
.text
.globl names_pass
.type names_pass, @function
names_pass:
    movl %edx, %eax
    cmpl %ecx, %eax
    cmovbl %ecx, %eax
    subl %esi, %eax
    jbe names_pass__bit
    shrl %eax
    addq %rax, 58265672(%r14)
names_pass__bit:
    testl %r8d, %r8d
    je names_pass__zero
    movl %edx, %edx
    movl %ecx, %ecx
    movq 58265664(%r14), %rax
    cmpq $2097134, %rax
    ja names_pass__full
    testl $512, 0(%r15,%rdx,4)
    je names_pass__v
    movl %edx, 58720320(%r14,%rax,4)
    addq $1, %rax
names_pass__v:
    testl $512, 0(%r15,%rcx,4)
    je names_pass__put
    movl %ecx, 58720320(%r14,%rax,4)
    addq $1, %rax
names_pass__put:
    movq %rax, 58265664(%r14)
    movl $8, %eax
    retq
names_pass__full:
    subq $8, %rsp
    callq names_replay
    addq $8, %rsp
names_pass__zero:
    xorl %eax, %eax
    retq
.size names_pass, .-names_pass
