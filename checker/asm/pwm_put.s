# @function pwm_put
.text
.globl pwm_put
.type pwm_put, @function
pwm_put:
    testl $1024, 0(%r15,%rdi,4)
    jne pwm_put__done
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $40, %rcx
    andq $-8, %rcx
    movq 1576(%r14), %r8
pwm_put__probe:
    movq (%r8,%rcx), %rdx
    testq %rdx, %rdx
    je pwm_put__new
    cmpl %edi, %edx
    je pwm_put__store
    addq $8, %rcx
    andq $16777208, %rcx
    jmp pwm_put__probe
pwm_put__new:
    movq 1584(%r14), %rdx
    cmpq $1048576, %rdx
    jae pwm_put__done
    addq $1, %rdx
    movq %rdx, 1584(%r14)
pwm_put__store:
    movl %esi, %edx
    shlq $32, %rdx
    orq %rdi, %rdx
    movq %rdx, (%r8,%rcx)
pwm_put__done:
    retq
.size pwm_put, .-pwm_put
