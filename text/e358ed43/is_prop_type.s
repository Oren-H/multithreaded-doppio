# @function is_prop_type

.text
.globl is_prop_type
.type is_prop_type, @function
is_prop_type:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    movq %rsi, %rbx
    movq %rsi, %rdx
    movl $1, %esi
    callq infer
    movl %eax, %edi
    movq %rbx, %rsi
    callq whnf
    cmpb $3, 0(%r15,%rax,4)
    jne is_prop_type__false
    movl 8(%r15,%rax,4), %edi
    movl 8456(%r14), %esi
    callq lvl_equiv
    cmpl $2, %eax
    je cl_decline
    popq %rbx
    retq
is_prop_type__false:
    xorl %eax, %eax
    popq %rbx
    retq
.size is_prop_type, .-is_prop_type
