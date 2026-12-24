# @function lpu_go lpu_go_set lpu_go_m lpu_subset
.text
.globl lpu_go
.type lpu_go, @function
lpu_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    testl $512, %eax
    je lpu_go__zero
lpu_go__t:
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne lpu_go_m__miss
    movq 4194312(%rbx,%rcx,8), %rax
    retq
lpu_go__zero:
    xorl %eax, %eax
    retq
lpu_go__other:
    movabsq $9223372036854775808, %rax
    movq %rdi, 4194304(%rbx,%rcx,8)
    movq %rax, 4194312(%rbx,%rcx,8)
    retq
lpu_go__param:
    movl 8(%r15,%rdi,4), %edx
    movl 256(%rbx), %r8d
    cmpl $63, %r8d
    jbe lpu_go__pc
    movl $63, %r8d
lpu_go__pc:
    xorl %r9d, %r9d
lpu_go__scan:
    cmpq %r8, %r9
    je lpu_go__new
    cmpl %edx, 0(%rbx,%r9,4)
    je lpu_go__bit
    addq $1, %r9
    jmp lpu_go__scan
lpu_go__new:
    cmpl $63, %r9d
    jae lpu_go__other
    movl %edx, 0(%rbx,%r9,4)
    leal 1(%r9), %r8d
    movl %r8d, 256(%rbx)
lpu_go__bit:
    movq %rcx, %r8
    movl %r9d, %ecx
    movl $1, %eax
    shlq %cl, %rax
    movq %rdi, 4194304(%rbx,%r8,8)
    movq %rax, 4194312(%rbx,%r8,8)
    retq
lpu_go__miss2:
    cmpb $6, %al
    je lpu_go_m__fr
    cmpb $7, %al
    je lpu_go_m__fr
    cmpb $20, %al
    je lpu_go__param
    cmpb $11, %al
    je lpu_go__down
    cmpb $2, %al
    je lpu_go__down
    cmpb $8, %al
    je lpu_go__let
    pushq %rbp
    pushq %r13
    pushq %r12
    movq %rdi, %rbp
    movq %rcx, %r12
    xorl %r13d, %r13d
    cmpb $4, %al
    je lpu_go__w1h
    cmpb $3, %al
    je lpu_go__w1l
    cmpb $21, %al
    je lpu_go__list
    cmpb $17, %al
    je lpu_go__w1l
    cmpb $18, %al
    je lpu_go__two
    cmpb $19, %al
    je lpu_go__two
    cmpb $1, %al
    je lpu_go_m__mark
    cmpb $9, %al
    je lpu_go_m__mark
    cmpb $10, %al
    je lpu_go_m__mark
    cmpb $16, %al
    je lpu_go_m__mark
    jmp cl_exhausted
lpu_go__down:
    pushq %rdi
    movl 12(%r15,%rdi,4), %edi
    callq lpu_go
    jmp lpu_go_m__put
lpu_go__w1h:
    movl 12(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    jmp lpu_go_m__mark
lpu_go__w1l:
    movl 8(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    jmp lpu_go_m__mark
lpu_go__two:
    movl 8(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    movl 12(%r15,%rbp,4), %edi
    callq lpu_go
    orq %rax, %r13
    jmp lpu_go_m__mark
lpu_go__let:
    pushq %rdi
    movl 8(%r15,%rdi,4), %edi
    callq lpu_go
    pushq %rax
    subq $8, %rsp
    movq 16(%rsp), %rdi
    movl 12(%r15,%rdi,4), %edi
    callq lpu_go
    orq %rax, 8(%rsp)
    movq 16(%rsp), %rdi
    movl 24(%r15,%rdi,4), %edi
    callq lpu_go
    addq $8, %rsp
    popq %rcx
    orq %rcx, %rax
    jmp lpu_go_m__put
lpu_go__list:
    xorl %r12d, %r12d
lpu_go__lloop:
    cmpq 8(%r15,%rbp,4), %r12
    je lpu_go__lend
    leaq (%r15,%rbp,4), %rcx
    movl 16(%rcx,%r12,4), %edi
    callq lpu_go
    orq %rax, %r13
    addq $1, %r12
    jmp lpu_go__lloop
lpu_go__lend:
    movl %ebp, %r12d
    andl $0x1ffffe, %r12d
    jmp lpu_go_m__mark
.size lpu_go, .-lpu_go
.globl lpu_go_set
.type lpu_go_set, @function
lpu_go_set:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    jmp lpu_go__t
.size lpu_go_set, .-lpu_go_set
.globl lpu_go_m
.type lpu_go_m, @function
lpu_go_m:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
lpu_go_m__miss:
    cmpb $5, %al
    jne lpu_go__miss2
lpu_go_m__fr:
    pushq %rdi
    movl 4(%r15,%rdi,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je lpu_go_m__c3z
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne lpu_go_m__c1m
    movq 4194312(%rbx,%rcx,8), %rax
lpu_go_m__k1:
    movq 0(%rsp), %rdi
    movl 8(%r15,%rdi,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je lpu_go_m__put
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    cmpq %rdi, 4194304(%rbx,%rcx,8)
    jne lpu_go_m__c2m
    orq 4194312(%rbx,%rcx,8), %rax
lpu_go_m__put:
    popq %rdi
    movl %edi, %ecx
    andl $0x1ffffe, %ecx
    movq %rdi, 4194304(%rbx,%rcx,8)
    movq %rax, 4194312(%rbx,%rcx,8)
    retq
lpu_go_m__c1m:
    callq lpu_go_m
    jmp lpu_go_m__k1
lpu_go_m__c2m:
    pushq %rax
    subq $8, %rsp
    callq lpu_go_m
    addq $8, %rsp
    popq %rcx
    orq %rcx, %rax
    jmp lpu_go_m__put
lpu_go_m__c3z:
    xorl %eax, %eax
    jmp lpu_go_m__k1
lpu_go_m__mark:
    movq %rbp, 4194304(%rbx,%r12,8)
    movq %r13, 4194312(%rbx,%r12,8)
    movq %r13, %rax
    popq %r12
    popq %r13
    popq %rbp
    retq
.size lpu_go_m, .-lpu_go_m
.globl lpu_subset
.type lpu_subset, @function
lpu_subset:
    movl 0(%rdi), %r8d
    movl 256(%rbx), %r10d
    cmpl $63, %r10d
    jbe lpu_subset__c
    movl $63, %r10d
lpu_subset__c:
    testq %rsi, %rsi
    je lpu_subset__yes
lpu_subset__b:
    bsrq %rsi, %rcx
    cmpq %r10, %rcx
    jae lpu_subset__no
    movl 0(%rbx,%rcx,4), %edx
    xorl %r9d, %r9d
lpu_subset__s:
    cmpq %r8, %r9
    je lpu_subset__no
    cmpl %edx, 4(%rdi,%r9,4)
    je lpu_subset__f
    addq $1, %r9
    jmp lpu_subset__s
lpu_subset__f:
    movl $1, %r11d
    shlq %cl, %r11
    xorq %r11, %rsi
    jne lpu_subset__b
lpu_subset__yes:
    movl $1, %eax
    retq
lpu_subset__no:
    xorl %eax, %eax
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
    retq
    retq
.size lpu_subset, .-lpu_subset
