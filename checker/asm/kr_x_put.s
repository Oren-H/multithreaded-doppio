# @function kr_x_put
.text
.globl kr_x_put
.type kr_x_put, @function
kr_x_put:
    cmpb $0, 1240(%r14)
    jne kr_x_put__eager
    movl $0, %r9d
    cmpl $0, %esi
    je kr_x_put__guard
    movl $1, %r9d
    cmpl $1, %esi
    je kr_x_put__guard
    movl $6, %r9d
    cmpl $4, %esi
    je kr_x_put__want
    retq
kr_x_put__want:
    cmpq $0, 536(%r14)
    je kr_x_put__guard
    retq
kr_x_put__eager:
    movl $2, %r9d
    cmpl $2, %esi
    je kr_x_put__guard
    movl $3, %r9d
    cmpl $0, %esi
    je kr_x_put__guard
    movl $4, %r9d
    cmpl $3, %esi
    je kr_x_put__guard
    movl $5, %r9d
    cmpl $1, %esi
    je kr_x_put__guard
    retq
kr_x_put__guard:
    testl $1024, 0(%r15,%rdi,4)
    jne kr_x_put__fresh
kr_x_put__find:
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
kr_x_put__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_x_put__new
    cmpl %edi, %ecx
    je kr_x_put__hit
    addq $8, %rax
    testb $127, %al
    jne kr_x_put__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp kr_x_put__probe
kr_x_put__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    movl %edx, (%rcx,%r9,4)
    retq
kr_x_put__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae kr_x_put__done
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae kr_x_put__done
    addq $1, 576(%r14)
    addq $1, 552(%r14)
    movq %r10, %rsi
    shlq $32, %rsi
    orq %rdi, %rsi
    movq %rsi, (%r8,%rax)
    shlq $5, %r10
    addq 888(%r14), %r10
    movq $0, (%r10)
    movq $0, 8(%r10)
    movq $0, 16(%r10)
    movq $0, 24(%r10)
    movl %edx, (%r10,%r9,4)
kr_x_put__done:
    retq
kr_x_put__fresh:
    pushq %rdi
    pushq %rdx
    pushq %r9
    callq kr_fresh
    popq %r9
    popq %rdx
    popq %rdi
    testl $1024, 0(%r15,%rdi,4)
    je kr_x_put__find
    cmpq $0, 536(%r14)
    jne lm_put
    retq
.size kr_x_put, .-kr_x_put
