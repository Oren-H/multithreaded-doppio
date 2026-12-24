# @function kr_x_seen kr_x_seen_by
.text
.globl kr_x_seen
.type kr_x_seen, @function
kr_x_seen:
    testl $1024, 0(%r15,%rdi,4)
    jne kr_x_seen__two
    movl $7, %r9d
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
kr_x_seen__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_x_seen__new
    cmpl %edi, %ecx
    je kr_x_seen__hit
    addq $8, %rax
    testb $127, %al
    jne kr_x_seen__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp kr_x_seen__probe
kr_x_seen__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    movl (%rcx,%r9,4), %eax
    movl $1, (%rcx,%r9,4)
    retq
kr_x_seen__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae kr_x_seen__two
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae kr_x_seen__two
    addq $1, 576(%r14)
    addq $1, 552(%r14)
    movq %r10, %rsi
    shlq $32, %rsi
    orq %rdi, %rsi
    movq %rsi, (%r8,%rax)
    shlq $5, %r10
    addq 888(%r14), %r10
    movq $0, (%r10)
    movq $0, 8(%r10)
    movq $0, 16(%r10)
    movq $0, 24(%r10)
    movl $1, (%r10,%r9,4)
    xorl %eax, %eax
    retq
kr_x_seen__two:
    movl $2, %eax
    retq
.size kr_x_seen, .-kr_x_seen
.globl kr_x_seen_by
.type kr_x_seen_by, @function
kr_x_seen_by:
    leal 3(%rsi), %r11d
    testl $1024, 0(%r15,%rdi,4)
    jne kr_x_seen_by__two
    movl $7, %r9d
    leaq 15360(,%rdi,4), %rax
    andq 560(%r14), %rax
    movq 880(%r14), %r8
kr_x_seen_by__probe:
    movq (%r8,%rax), %rcx
    testq %rcx, %rcx
    je kr_x_seen_by__new
    cmpl %edi, %ecx
    je kr_x_seen_by__hit
    addq $8, %rax
    testb $127, %al
    jne kr_x_seen_by__probe
    subq $8, %rsp
    callq kr_far_x
    addq $8, %rsp
    jmp kr_x_seen_by__probe
kr_x_seen_by__hit:
    shrq $32, %rcx
    shlq $5, %rcx
    addq 888(%r14), %rcx
    cmpl $0, (%rcx)
    jne kr_x_seen_by__two
    movl (%rcx,%r9,4), %eax
    testl %eax, %eax
    je kr_x_seen_by__first
    cmpl %r11d, %eax
    jne kr_x_seen_by__two
    movl $1, %eax
    retq
kr_x_seen_by__first:
    movl %r11d, (%rcx,%r9,4)
    retq
kr_x_seen_by__new:
    movq 576(%r14), %rcx
    cmpq 584(%r14), %rcx
    jae kr_x_seen_by__two
    movq 552(%r14), %r10
    cmpq 2152(%r14), %r10
    jae kr_x_seen_by__two
    addq $1, 576(%r14)
    addq $1, 552(%r14)
    movq %r10, %rsi
    shlq $32, %rsi
    orq %rdi, %rsi
    movq %rsi, (%r8,%rax)
    shlq $5, %r10
    addq 888(%r14), %r10
    movq $0, (%r10)
    movq $0, 8(%r10)
    movq $0, 16(%r10)
    movq $0, 24(%r10)
    movl %r11d, (%r10,%r9,4)
    xorl %eax, %eax
    retq
kr_x_seen_by__two:
    movl $2, %eax
    retq
.size kr_x_seen_by, .-kr_x_seen_by
