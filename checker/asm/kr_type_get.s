# @function kr_type_get
.text
.globl kr_type_get
.type kr_type_get, @function
kr_type_get:
    cmpb $0, 1240(%r14)
    jne kr_type_get__eager
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe kr_type_get__t1m
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    je kr_type_get__miss
    retq
kr_type_get__t1m:
    leaq 5120(,%rdi,4), %rax
    andq 1544(%r14), %rax
    movq 1536(%r14), %rcx
kr_type_get__probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je kr_type_get__t1miss
    cmpl %edi, %edx
    je kr_type_get__t1hit
    addq $8, %rax
    testb $127, %al
    jne kr_type_get__probe
    subq $8, %rsp
    callq kr_far_t1m
    addq $8, %rsp
    jmp kr_type_get__probe
kr_type_get__t1hit:
    movq %rdx, %rax
    shrq $32, %rax
    je kr_type_get__miss
    retq
kr_type_get__t1miss:
    xorl %eax, %eax
kr_type_get__miss:
    cmpq $0, 536(%r14)
    jne kr_type_get__phase
    retq
kr_type_get__phase:
    movl $6, %r9d
    jmp lm_get
kr_type_get__eager:
    movl $3, %esi
    jmp kr_x_get
.size kr_type_get, .-kr_type_get
