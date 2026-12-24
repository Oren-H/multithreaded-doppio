# @function kr_far kr_far_t1m kr_far_t2m kr_far_x
.text
.globl kr_far
.type kr_far, @function
kr_far:
    pushq %rcx
    pushq %rdx
    pushq %r10
    movq %rdi, %rdx
    movl $64, %r10d
kr_far__place:
    imulq $-1640531535, %rdx, %rdx
    movq %rdx, %rax
    shrq $17, %rax
    andq %r9, %rax
    andq $-128, %rax
kr_far__look:
    movl (%r8,%rax), %ecx
    testl %ecx, %ecx
    je kr_far__ret
    cmpl %edi, %ecx
    je kr_far__ret
    addq $8, %rax
    testb $127, %al
    jne kr_far__look
    subl $1, %r10d
    jne kr_far__place
kr_far__on:
    andq %r9, %rax
    movl (%r8,%rax), %ecx
    testl %ecx, %ecx
    je kr_far__ret
    cmpl %edi, %ecx
    je kr_far__ret
    addq $8, %rax
    jmp kr_far__on
kr_far__ret:
    popq %r10
    popq %rdx
    popq %rcx
    retq
.size kr_far, .-kr_far
.globl kr_far_t1m
.type kr_far_t1m, @function
kr_far_t1m:
    pushq %r8
    pushq %r9
    subq $8, %rsp
    movq 1536(%r14), %r8
    movq 1544(%r14), %r9
    callq kr_far
    addq $8, %rsp
    popq %r9
    popq %r8
    retq
.size kr_far_t1m, .-kr_far_t1m
.globl kr_far_t2m
.type kr_far_t2m, @function
kr_far_t2m:
    pushq %r8
    pushq %r9
    subq $8, %rsp
    movq 1496(%r14), %r8
    movq 1504(%r14), %r9
    callq kr_far
    addq $8, %rsp
    popq %r9
    popq %r8
    retq
.size kr_far_t2m, .-kr_far_t2m
.globl kr_far_x
.type kr_far_x, @function
kr_far_x:
    pushq %r8
    pushq %r9
    subq $8, %rsp
    movq 880(%r14), %r8
    movq 560(%r14), %r9
    callq kr_far
    addq $8, %rsp
    popq %r9
    popq %r8
    retq
.size kr_far_x, .-kr_far_x
