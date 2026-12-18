# @function inst_spine

.text
.globl inst_spine
.type inst_spine, @function
inst_spine:
    leaq 1(%rcx), %rax
    cmpq %rax, %rdx
    jne inst_spine__chain0
    leaq (%rsi,%rdx,4), %rsi
    xorl %ecx, %ecx
    jmp inst_rev_range_m
inst_spine__chain0:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rsi, %rbx
    movq %rdx, %rbp
    xorl %r12d, %r12d
    movq %rcx, %r13
    movl %edi, %eax
inst_spine__chain:
    cmpq %rbp, %r12
    je inst_spine__out
    movl %eax, %edi
    movl (%rbx,%r12,4), %esi
    movq %r13, %rdx
    callq inst1_m
    movl %eax, %eax
    addq $1, %r12
    testq %r13, %r13
    je inst_spine__chain
    subq $1, %r13
    jmp inst_spine__chain
inst_spine__out:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size inst_spine, .-inst_spine
