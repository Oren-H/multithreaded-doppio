# @function kr_type_put
.text
.globl kr_type_put
.type kr_type_put, @function
kr_type_put:
    cmpb $0, 1240(%r14)
    jne kr_type_put__eager
    testl $1024, 0(%r15,%rdi,4)
    jne kr_type_put__fresh
kr_type_put__write:
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe kr_type_put__t1m
    movl %esi, 16(%r15,%rdi,4)
kr_type_put__done:
    retq
kr_type_put__t1m:
    leaq 5120(,%rdi,4), %rax
    andq 1544(%r14), %rax
    movq 1536(%r14), %r8
kr_type_put__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_type_put__new
    cmpl %edi, %ecx
    je kr_type_put__store
    addq $8, %rax
    testb $127, %al
    jne kr_type_put__probe
    subq $8, %rsp
    callq kr_far_t1m
    addq $8, %rsp
    jmp kr_type_put__probe
kr_type_put__new:
    movq 1560(%r14), %rcx
    cmpq 1568(%r14), %rcx
    jae kr_type_put__t1done
    addq $1, %rcx
    movq %rcx, 1560(%r14)
kr_type_put__store:
    movl %edi, %r10d
    shrl $6, %r10d
    movl %edi, %ecx
    shrl %ecx
    movl $1, %r9d
    shll %cl, %r9d
    orl %r9d, -268435456(%r15,%r10,4)
    movl %esi, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movq %rdx, (%r8,%rax)
kr_type_put__t1done:
    retq
kr_type_put__fresh:
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    callq kr_fresh
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    je kr_type_put__write
    cmpq $0, 536(%r14)
    jne kr_type_put__phase
    retq
kr_type_put__phase:
    movl %esi, %edx
    movl $6, %r9d
    jmp lm_put
kr_type_put__eager:
    movl %esi, %edx
    movl $3, %esi
    jmp kr_x_put
.size kr_type_put, .-kr_type_put
