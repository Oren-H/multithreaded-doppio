# @function kr_x_put_w
.text
.globl kr_x_put_w
.type kr_x_put_w, @function
kr_x_put_w:
    cmpb $0, 1240(%r14)
    jne kr_x_put_w__old
    testl $1024, 0(%r15,%rdi,4)
    jne kr_x_put_w__old
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
kr_x_put_w__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_x_put_w__new
    cmpl %edi, %ecx
    je kr_x_put_w__hit
    addq $8, %rax
    testb $127, %al
    jne kr_x_put_w__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp kr_x_put_w__probe
kr_x_put_w__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    movl %edx, (%rcx)
    retq
kr_x_put_w__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae kr_x_put_w__full
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae kr_x_put_w__full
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
    movl %edx, (%r10)
kr_x_put_w__done:
    retq
kr_x_put_w__full:
    cmpq 3768(%r14), %r11
    jne kr_x_put_w__done
    cmpq $0, 536(%r14)
    jne kr_x_put_w__done
    cmpw $0, 2(%r15,%rdi,4)
    jne kr_x_put_w__done
    jmp kr_x2_put
kr_x_put_w__old:
    movl $0, %esi
    jmp kr_x_put
.size kr_x_put_w, .-kr_x_put_w
