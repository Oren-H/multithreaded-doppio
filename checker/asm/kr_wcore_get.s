# @function kr_wcore_get
.text
.globl kr_wcore_get
.type kr_wcore_get, @function
kr_wcore_get:
    cmpb $0, 1240(%r14)
    jne kr_wcore_get__eager
    movzbl 0(%r15,%rdi,4), %eax
    subl $5, %eax
    cmpl $2, %eax
    jbe kr_wcore_get__t2m
    movl 20(%r15,%rdi,4), %eax
    testl %eax, %eax
    je kr_wcore_get__miss
    retq
kr_wcore_get__miss:
    cmpq $0, 536(%r14)
    jne kr_wcore_get__phase
    retq
kr_wcore_get__phase:
    movl $7, %r9d
    jmp lm_get
kr_wcore_get__eager:
    movl $2, %esi
    jmp kr_x_get
kr_wcore_get__t2m:
    pushq %rcx
    pushq %rdx
    leaq 10240(,%rdi,4), %rax
    andq 1504(%r14), %rax
    movq 1496(%r14), %rcx
kr_wcore_get__probe:
    movq (%rcx,%rax), %rdx
    testq %rdx, %rdx
    je kr_wcore_get__t2miss
    cmpl %edi, %edx
    je kr_wcore_get__hit
    addq $8, %rax
    testb $127, %al
    jne kr_wcore_get__probe
    subq $8, %rsp
    callq kr_far_t2m
    addq $8, %rsp
    jmp kr_wcore_get__probe
kr_wcore_get__hit:
    shrq $32, %rdx
    movl %edx, %eax
    popq %rdx
    popq %rcx
    testl %eax, %eax
    je kr_wcore_get__miss
    retq
kr_wcore_get__t2miss:
    popq %rdx
    popq %rcx
    xorl %eax, %eax
    jmp kr_wcore_get__miss
.size kr_wcore_get, .-kr_wcore_get
