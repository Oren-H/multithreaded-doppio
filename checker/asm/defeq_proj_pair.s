# @function defeq_proj_pair

.text
.globl defeq_proj_pair
.type defeq_proj_pair, @function
defeq_proj_pair:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $11, %eax
    jne defeq_proj_pair__false
    movzbl 0(%r15,%rsi,4), %eax
    cmpl $11, %eax
    jne defeq_proj_pair__false
    movl 8(%r15,%rdi,4), %eax
    cmpl 8(%r15,%rsi,4), %eax
    jne defeq_proj_pair__false
    movq 24(%r15,%rdi,4), %r9
    cmpq 24(%r15,%rsi,4), %r9
    jne defeq_proj_pair__false
    movq %rdx, %r8
    movl 12(%r15,%rsi,4), %ecx
    movl 12(%r15,%rdi,4), %edx
    movq %r9, %rsi
    movl %eax, %edi
    subq $8, %rsp
    callq lazy_delta_proj
    addq $8, %rsp
    retq
defeq_proj_pair__false:
    xorl %eax, %eax
    retq
.size defeq_proj_pair, .-defeq_proj_pair
