# @function kr_x_get
.text
.globl kr_x_get
.type kr_x_get, @function
kr_x_get:
    cmpb $0, 1240(%r14)
    jne kr_x_get__eager
    movl $0, %r9d
    cmpl $0, %esi
    je kr_x_get__find
    movl $1, %r9d
    cmpl $1, %esi
    je kr_x_get__find
    movl $6, %r9d
    cmpl $4, %esi
    je kr_x_get__want
    xorl %eax, %eax
    retq
kr_x_get__want:
    cmpq $0, 536(%r14)
    je kr_x_get__find
    xorl %eax, %eax
    retq
kr_x_get__eager:
    movl $3, %r9d
    cmpl $0, %esi
    je kr_x_get__find
    movl $2, %r9d
    cmpl $2, %esi
    je kr_x_get__find
    movl $4, %r9d
    cmpl $3, %esi
    je kr_x_get__find
    movl $5, %r9d
    cmpl $1, %esi
    je kr_x_get__find
    xorl %eax, %eax
    retq
kr_x_get__find:
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
kr_x_get__probe:
    movq (%r8,%rax), %rdx
    testq %rdx, %rdx
    je kr_x_get__miss
    cmpl %edi, %edx
    je kr_x_get__hit
    addq $8, %rax
    testb $127, %al
    jne kr_x_get__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp kr_x_get__probe
kr_x_get__hit:
    shrq $32, %rdx
    shlq $5, %rdx
    addq 888(%r14), %rdx
    movl (%rdx,%r9,4), %eax
    testl %eax, %eax
    je kr_x_get__miss
    retq
kr_x_get__miss:
    cmpq $0, 3888(%r14)
    jne kr_x_get_more
    xorl %eax, %eax
    retq
.size kr_x_get, .-kr_x_get
