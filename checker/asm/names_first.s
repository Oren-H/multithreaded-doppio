# @function names_first names_replay
.text
.globl names_first
.type names_first, @function
names_first:
    movl $2, %eax
    cmpq $0, 58265664(%r14)
    je names_first__ret
    testl $512, 0(%r15,%rsi,4)
    je names_first__ret
    pushq %rbx
    pushq %r12
    pushq %rsi
    movq %rdi, %r12
    leaq 276824064(%r14), %rbx
    movl %esi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rsi, 4194304(%rbx,%rcx,8)
    jne names_first__try
    movq 4194312(%rbx,%rcx,8), %rsi
    testq %rsi, %rsi
    js names_first__try
    callq lpu_subset
    testl %eax, %eax
    je names_first__out
names_first__keep:
    movq 58265664(%r14), %rax
    cmpq $2097136, %rax
    jae names_first__late
    movq 0(%rsp), %rcx
    movl %ecx, 58720320(%r14,%rax,4)
    addq $1, 58265664(%r14)
    movl $1, %eax
names_first__out:
    addq $8, %rsp
    popq %r12
    popq %rbx
names_first__ret:
    retq
names_first__try:
    addl $1, 532(%r14)
    jb names_first__wrap
names_first__go:
    movq 928(%r14), %rbx
    addq $6291456, %rbx
    movq 0(%rsp), %rdi
    movq 58265672(%r14), %r10
    addq $0, %r10
    callq lp_mark
    testl %eax, %eax
    je names_first__late
    cmpq 58265672(%r14), %r10
    jae names_first__keep
    movq %r10, 58265672(%r14)
    jmp names_first__keep
names_first__late:
    callq names_replay
    movl $2, %eax
    jmp names_first__out
names_first__wrap:
    callq walk_wrap
    jmp names_first__go
    xorl %eax, %eax
    retq
.size names_first, .-names_first
.globl names_replay
.type names_replay, @function
names_replay:
    pushq %rbx
    pushq %r12
    subq $8, %rsp
    leaq 276824064(%r14), %rbx
    xorl %r12d, %r12d
names_replay__loop:
    cmpq 58265664(%r14), %r12
    jae names_replay__done
    movl 58720320(%r14,%r12,4), %edi
    callq lpu_go_set
    testq %rax, %rax
    jns names_replay__next
    movl 58720320(%r14,%r12,4), %edi
    callq lpu2_go
names_replay__next:
    addq $1, %r12
    jmp names_replay__loop
names_replay__done:
    movq $0, 58265664(%r14)
    movq $0, 58265672(%r14)
    addq $8, %rsp
    popq %r12
    popq %rbx
    retq
.size names_replay, .-names_replay
