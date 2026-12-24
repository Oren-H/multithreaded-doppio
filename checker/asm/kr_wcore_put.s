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
    leaq 10240(,%rdi,4), %rax
    andq 1504(%r14), %rax
    movq 1496(%r14), %r8
kr_wcore_put__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_wcore_put__new
    cmpl %edi, %ecx
    je kr_wcore_put__store
    addq $8, %rax
    testb $127, %al
    jne kr_wcore_put__probe
    subq $8, %rsp
    callq kr_far_t2m
    addq $8, %rsp
    jmp kr_wcore_put__probe
kr_wcore_put__new:
    movq 1520(%r14), %rcx
    cmpq 1528(%r14), %rcx
    jae kr_wcore_put__done
    addq $1, 1520(%r14)
    movl %edi, (%r8,%rax)
kr_wcore_put__store:
    movl %esi, 4(%r8,%rax)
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
