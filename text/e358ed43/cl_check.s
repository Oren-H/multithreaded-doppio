# @function cl_check cl_parse cl_fold

.text
.globl cl_check
.type cl_check, @function
cl_check:
    movq %r8, %rax
    negq %rax
    andl $2097151, %eax
    leaq 2097152(%rax), %r11
    cmpq %r11, %r9
    jb cl_check__small
    leaq (%r8,%rax), %r10
    leaq 0(%r10), %r11
    movq %rsp, 0(%r11)
    movq %rbx, 8(%r11)
    movq %rbp, 16(%r11)
    movq %r12, 24(%r11)
    movq %r13, 32(%r11)
    movq %r14, 40(%r11)
    movq %r15, 48(%r11)
    movq %r11, %r14
    movq %r10, 512(%r14)
    movq %rdi, 1408(%r14)
    movq %rsi, 520(%r14)
    movq %rdx, 1416(%r14)
    movq %rcx, 1424(%r14)
    subq %rax, %r9
    movq %r9, 1208(%r14)
    movabsq $4611686018427387904, %rax
    movq %rax, 64(%r14)
    leaq 2097152(%r10), %rsp
    callq entry_layout
    movq 2144(%r14), %r15
    movq 1216(%r14), %rsp
    callq fr_main
    callq cap_tiers
    callq drv_fold
    movl $0, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
cl_check__small:
    movl $3, %eax
    retq
.size cl_check, .-cl_check

.globl cl_parse
.type cl_parse, @function
cl_parse:
    movq %r8, %rax
    negq %rax
    andl $2097151, %eax
    leaq 2097152(%rax), %r11
    cmpq %r11, %r9
    jb cl_parse__small
    leaq (%r8,%rax), %r10
    leaq 0(%r10), %r11
    movq %rsp, 0(%r11)
    movq %rbx, 8(%r11)
    movq %rbp, 16(%r11)
    movq %r12, 24(%r11)
    movq %r13, 32(%r11)
    movq %r14, 40(%r11)
    movq %r15, 48(%r11)
    movq %r11, %r14
    movq $0, 4088(%r14)
    movq %r10, 512(%r14)
    movq %rdi, 1408(%r14)
    movq %rsi, 520(%r14)
    movq %rdx, 1416(%r14)
    movq %rcx, 1424(%r14)
    subq %rax, %r9
    movq %r9, 1208(%r14)
    movabsq $4611686018427387904, %rax
    movq %rax, 64(%r14)
    leaq 2097152(%r10), %rsp
    callq entry_layout
    movq 2144(%r14), %r15
    movq 1216(%r14), %rsp
    callq fr_main
    movq %r14, 4088(%r14)
    movl $4, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
cl_parse__small:
    movl $3, %eax
    retq
.size cl_parse, .-cl_parse

.globl cl_fold
.type cl_fold, @function
cl_fold:
    movq %r8, %rax
    negq %rax
    andl $2097151, %eax
    leaq 2097152(%rax), %r11
    cmpq %r11, %r9
    jb cl_fold__noclaim
    leaq (%r8,%rax), %r10
    leaq 0(%r10), %r11
    cmpq %r11, 4088(%r11)
    jne cl_fold__noclaim
    cmpq %r10, 512(%r11)
    jne cl_fold__noclaim
    movq 1208(%r11), %r10
    addq %rax, %r10
    cmpq %r9, %r10
    jne cl_fold__noclaim
    cmpq %rdx, 1416(%r11)
    jne cl_fold__noclaim
    cmpq %rcx, 1424(%r11)
    jne cl_fold__noclaim
    cmpq %rdi, 1408(%r11)
    jne cl_fold__noclaim
    cmpq %rsi, 520(%r11)
    jne cl_fold__noclaim
    movq %rsp, 0(%r11)
    movq %rbx, 8(%r11)
    movq %rbp, 16(%r11)
    movq %r12, 24(%r11)
    movq %r13, 32(%r11)
    movq %r14, 40(%r11)
    movq %r15, 48(%r11)
    movq %r11, %r14
    movq $0, 4088(%r14)
    movq 2144(%r14), %r15
    movq 1216(%r14), %rsp
    callq cap_tiers
    callq drv_fold
    movl $0, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
cl_fold__noclaim:
    movl $3, %eax
    retq
.size cl_fold, .-cl_fold
