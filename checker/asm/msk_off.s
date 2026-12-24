# @function msk_off
.text
.globl msk_off
.type msk_off, @function
msk_off:
    movq 4048(%r14), %r8
    testq %r8, %r8
    je msk_off__cap
    addq %r8, 1072(%r14)
    movq $0, 4048(%r14)
    pushq %rax
    pushq %rdi
    pushq %rsi
    movq 1040(%r14), %rdi
    subq $536868800, %rdi
    movl $536868800, %esi
    callq cap_zero_seen
    popq %rsi
    popq %rdi
    popq %rax
msk_off__cap:
    movq 1072(%r14), %r8
    movq %r8, %r9
    movq %r8, %r10
    retq
.size msk_off, .-msk_off
