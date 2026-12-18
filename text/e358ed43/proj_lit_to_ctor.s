# @function proj_lit_to_ctor

.text
.globl proj_lit_to_ctor
.type proj_lit_to_ctor, @function
proj_lit_to_ctor:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl %edi, %eax
    cmpb $10, 0(%r15,%rax,4)
    je proj_lit_to_ctor__lit
    retq
proj_lit_to_ctor__lit:
    pushq %rbx
    pushq %r12
    pushq %r13
    movl %edi, %ebx
    movq %rsi, %r12
    movl $2, %edi
    callq lit_ok
    testl %eax, %eax
    je proj_lit_to_ctor__keep
    movl 8(%r15,%rbx,4), %edi
    callq str_lit_to_ctor
    movl %eax, %edi
    movq %r12, %rsi
    callq whnf
    movl %eax, %eax
    jmp proj_lit_to_ctor__out
proj_lit_to_ctor__keep:
    movl %ebx, %eax
proj_lit_to_ctor__out:
    popq %r13
    popq %r12
    popq %rbx
    retq
.size proj_lit_to_ctor, .-proj_lit_to_ctor
