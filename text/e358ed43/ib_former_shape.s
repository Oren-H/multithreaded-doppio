# @function ib_former_shape

.text
.globl ib_former_shape
.type ib_former_shape, @function
ib_former_shape:
    subq $8, %rsp
    callq ib_pi_result
    cmpb $3, 0(%r15,%rax,4)
    jne ib_former_shape__none
    movl 8(%r15,%rax,4), %edi
    movq %rdi, (%rsp)
    callq lvl_zeroness
    movl %eax, %edx
    movq (%rsp), %rax
    addq $8, %rsp
    retq
ib_former_shape__none:
    xorl %eax, %eax
    movl $1, %edx
    addq $8, %rsp
    retq
.size ib_former_shape, .-ib_former_shape
