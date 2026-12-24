# @function inst_low
.text
.globl inst_low
.type inst_low, @function
inst_low:
    movslq (%r15,%rdi,4), %r8
    sarq $16, %r8
    subq %rcx, %r8
    cmpq %rdx, %r8
    ja inst_rev_range_c__kept
    leaq 4096(%rsp), %r8
    cmpq 56(%r14), %r8
    jb cl_exhausted
    movq %rsi, 448(%r14)
    movq %rdx, 456(%r14)
    pushq %rbp
    movq %rcx, %rbp
    callq inst_rev_go_p
    popq %rbp
    retq
inst_low__lo:
    cmpq $65535, %r8
    jae inst_low__sat
inst_low__same:
    movl %edi, %eax
    retq
inst_low__sat:
    testq %rdx, %rdx
    je inst_low__same
    jmp cl_exhausted
.size inst_low, .-inst_low
