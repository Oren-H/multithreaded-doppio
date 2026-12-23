# @function cap_tiers
.text
.globl cap_tiers
.type cap_tiers, @function
cap_tiers:
    cmpq $0, 2184(%r14)
    je cap_tiers__ret
    movq 72(%r14), %rax
    leaq 67108864(%rax), %rcx
    movq 2192(%r14), %rdx
    cmpq %rdx, %rcx
    ja cl_exhausted
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, %r9
    shrq $2, %r9
    subq %r9, %r8
    movabsq $1099511627776, %r9
    cmpq %r9, %r8
    cmovaq %r9, %r8
    addq %rcx, %r8
    movq %rax, 2104(%r14)
    movl $0, (%r15,%rax,4)
    movl $0, 4(%r15,%rax,4)
    movq %rcx, 2048(%r14)
    movq %rcx, 2112(%r14)
    movq %r8, 2056(%r14)
    movq %rcx, 72(%r14)
    movq %rdx, 80(%r14)
    movq %rdx, 88(%r14)
    subq $3, 88(%r14)
cap_tiers__ret:
    retq
.size cap_tiers, .-cap_tiers
