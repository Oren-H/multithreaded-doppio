# @function ovl_push
.text
.globl ovl_push
.type ovl_push, @function
ovl_push:
    movq %rdi, %r10
    movq %rdi, %r11
    subq 1392(%r14), %r11
    cmpq $201326592, %r11
    jae cl_exhausted
    testl $7, %r11d
    jne cl_exhausted
    shrq $3, %r11
    movl 8(%r10), %edi
    testl %edi, %edi
    je cl_exhausted
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne cl_exhausted
    movq 536(%r14), %r9
    cmpq $1048576, %r9
    jae cl_exhausted
    cmpl $268435456, 528(%r14)
    jae cl_exhausted
    movq 1448(%r14), %rsi
    movl %edi, %ecx
    andl $2097151, %ecx
ovl_push__probe:
    movq (%rsi,%rcx,8), %r8
    testq %r8, %r8
    je ovl_push__put
    cmpl %edi, %r8d
    je ovl_push__put
    addl $1, %ecx
    andl $2097151, %ecx
    subq $1, 64(%r14)
    jb cl_exhausted
    jmp ovl_push__probe
ovl_push__put:
    movq %r9, %rax
    shlq $4, %rax
    addq 1400(%r14), %rax
    shlq $32, %r11
    movq %r11, %rdx
    orq %rcx, %rdx
    orq %rdi, %r11
    movq %r8, (%rax)
    movq %rdx, 8(%rax)
    movq %r11, (%rsi,%rcx,8)
    addq $1, %r9
    movq %r9, 536(%r14)
    addl $1, 528(%r14)
    cmpl $2147483648, 3860(%r14)
    jae cl_exhausted
    movl %r9d, 3888(%r14)
    jmp ovl_push_end
    movl $0, %eax
    xorl %eax, %eax
    retq
.size ovl_push, .-ovl_push
