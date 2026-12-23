# @function quick_defeq quick_defeq_ne
.text
.globl quick_defeq
.type quick_defeq, @function
quick_defeq:
    cmpl %esi, %edi
    je quick_defeq__true
    movzbl 0(%r15,%rdi,4), %eax
    movzbl 0(%r15,%rsi,4), %ecx
    cmpl %ecx, %eax
    jne quick_defeq__mixed
    movl $1736, %r8d
    shrq %cl, %r8
    testl $1, %r8d
    je quick_defeq__none
    cmpl $7, %eax
    je quick_defeq__bind
    cmpl $6, %eax
    je quick_defeq__bind
    cmpl $3, %eax
    je quick_defeq__sort
    cmpl $9, %eax
    je quick_defeq__false
    cmpl $10, %eax
    je quick_defeq__false
    jmp quick_defeq__none
quick_defeq__mixed:
    cmpl $9, %eax
    je quick_defeq__mixed_b
    cmpl $10, %eax
    jne quick_defeq__none
quick_defeq__mixed_b:
    cmpl $9, %ecx
    je quick_defeq__false
    cmpl $10, %ecx
    je quick_defeq__false
    jmp quick_defeq__none
quick_defeq__sort:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $8, %rsp
    movl 8(%r15,%rdi,4), %edi
    movl 8(%r15,%rsi,4), %esi
    callq lvl_equiv
    addq $8, %rsp
    cmpl $2, %eax
    je cl_decline
    retq
quick_defeq__bind:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $8, %rsp
    callq defeq_binders
    addq $8, %rsp
    retq
quick_defeq__true:
    movl $1, %eax
    retq
quick_defeq__false:
    xorl %eax, %eax
    retq
quick_defeq__none:
    movl $2, %eax
    retq
.size quick_defeq, .-quick_defeq
.globl quick_defeq_ne
.type quick_defeq_ne, @function
quick_defeq_ne:
    movzbl (%r15,%rdi,4), %eax
    movzbl (%r15,%rsi,4), %ecx
    cmpl %ecx, %eax
    jne quick_defeq_ne__mixed
    movl $1736, %r8d
    shrq %cl, %r8
    testl $1, %r8d
    je quick_defeq_ne__none
    cmpl $7, %eax
    je quick_defeq_ne__bind
    cmpl $6, %eax
    je quick_defeq_ne__bind
    cmpl $3, %eax
    je quick_defeq_ne__sort
    cmpl $9, %eax
    je quick_defeq_ne__false
    cmpl $10, %eax
    je quick_defeq_ne__false
    jmp quick_defeq_ne__none
quick_defeq_ne__mixed:
    cmpl $9, %eax
    je quick_defeq_ne__mixed_b
    cmpl $10, %eax
    jne quick_defeq_ne__none
quick_defeq_ne__mixed_b:
    cmpl $9, %ecx
    je quick_defeq_ne__false
    cmpl $10, %ecx
    je quick_defeq_ne__false
    jmp quick_defeq_ne__none
quick_defeq_ne__sort:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $8, %rsp
    movl 8(%r15,%rdi,4), %edi
    movl 8(%r15,%rsi,4), %esi
    callq lvl_equiv
    addq $8, %rsp
    cmpl $2, %eax
    je cl_decline
    retq
quick_defeq_ne__bind:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    subq $8, %rsp
    callq defeq_binders
    addq $8, %rsp
    retq
quick_defeq_ne__false:
    xorl %eax, %eax
    retq
quick_defeq_ne__none:
    movl $2, %eax
    retq
.size quick_defeq_ne, .-quick_defeq_ne
