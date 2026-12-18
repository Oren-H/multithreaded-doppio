# @function kr_wcore_put

.text
.globl kr_wcore_put
.type kr_wcore_put, @function
kr_wcore_put:
    cmpb $0, 1240(%r14)
    jne kr_wcore_put__eager
    testl $1024, 0(%r15,%rdi,4)
    jne kr_wcore_put__fresh
kr_wcore_put__write:

    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe kr_wcore_put__t2m
    movl %esi, 20(%r15,%rdi,4)
    retq

kr_wcore_put__t2m:
    movabsq $11400714819323198485, %rax
    imulq %rdi, %rax
    movzbl 1512(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 1496(%r14), %r8
kr_wcore_put__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_wcore_put__new
    cmpl %edi, %ecx
    je kr_wcore_put__store
    addq $8, %rax
    andq 1504(%r14), %rax
    jmp kr_wcore_put__probe
kr_wcore_put__new:
    movq 1520(%r14), %rcx
    cmpq 1528(%r14), %rcx
    jae kr_wcore_put__done
    addq $1, %rcx
    movq %rcx, 1520(%r14)
kr_wcore_put__store:
    movl %esi, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movq %rdx, (%r8,%rax)
kr_wcore_put__done:
    retq
kr_wcore_put__fresh:
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    callq kr_fresh
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    je kr_wcore_put__write
    cmpq $0, 536(%r14)
    jne kr_wcore_put__phase
    retq
kr_wcore_put__phase:
    movl %esi, %edx
    movl $7, %r9d
    jmp lm_put
kr_wcore_put__eager:
    movl %esi, %edx
    movl $2, %esi
    jmp kr_x_put
.size kr_wcore_put, .-kr_wcore_put
