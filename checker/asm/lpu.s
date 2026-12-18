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
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $40, %rcx
    andq $-16, %rcx
    addq %rbx, %rcx
    cmpq %rdi, 4194304(%rcx)
    jne lpu_go__miss
    movq 4194312(%rcx), %rax
    retq
lpu_go__zero:
    xorl %eax, %eax
    retq
lpu_go__other:
    movabsq $9223372036854775808, %rax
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
    movq %rdi, 4194304(%r8)
    movq %rax, 4194312(%r8)
    retq
lpu_go__miss:
    cmpb $20, %al
    je lpu_go__param
    pushq %rbp
    pushq %r13
    pushq %r12
    movq %rdi, %rbp
    movq %rcx, %r12
    xorl %r13d, %r13d
    cmpb $5, %al
    je lpu_go__c3
    cmpb $4, %al
    je lpu_go__w1h
    cmpb $7, %al
    je lpu_go__c3
    cmpb $6, %al
    je lpu_go__c3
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
    cmpb $2, %al
    je lpu_go__w1h
    cmpb $11, %al
    je lpu_go__w1h
    cmpb $8, %al
    je lpu_go__let
    cmpb $1, %al
    je lpu_go__mark
    cmpb $9, %al
    je lpu_go__mark
    cmpb $10, %al
    je lpu_go__mark
    cmpb $16, %al
    je lpu_go__mark
    jmp cl_exhausted
lpu_go__w1h:
    movl 12(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    jmp lpu_go__mark
lpu_go__w1l:
    movl 8(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    jmp lpu_go__mark
lpu_go__two:
    movl 8(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    movl 12(%r15,%rbp,4), %edi
    callq lpu_go
    orq %rax, %r13
    jmp lpu_go__mark
lpu_go__let:
    movl 8(%r15,%rbp,4), %edi
    callq lpu_go
    movq %rax, %r13
    movl 12(%r15,%rbp,4), %edi
    callq lpu_go
    orq %rax, %r13
    movl 24(%r15,%rbp,4), %edi
    callq lpu_go
    orq %rax, %r13
    jmp lpu_go__mark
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
    movabsq $11400714819323198485, %r12
    imulq %rbp, %r12
    shrq $40, %r12
    andq $-16, %r12
    addq %rbx, %r12
    jmp lpu_go__mark
lpu_go__c3:
    movl 4(%r15,%rbp,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je lpu_go__k1
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $40, %rcx
    andq $-16, %rcx
    cmpq %rdi, 4194304(%rbx,%rcx)
    jne lpu_go__c1m
    movq 4194312(%rbx,%rcx), %r13
    jmp lpu_go__k1
lpu_go__c1m:
    callq lpu_go_m
    movq %rax, %r13
lpu_go__k1:
    movl 8(%r15,%rbp,4), %edi
    testl $512, 0(%r15,%rdi,4)
    je lpu_go__mark
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $40, %rcx
    andq $-16, %rcx
    cmpq %rdi, 4194304(%rbx,%rcx)
    jne lpu_go__c2m
    orq 4194312(%rbx,%rcx), %r13
    jmp lpu_go__mark
lpu_go__c2m:
    callq lpu_go_m
    orq %rax, %r13
lpu_go__mark:
    movq %rbp, 4194304(%r12)
    movq %r13, 4194312(%r12)
    movq %r13, %rax
    popq %r12
    popq %r13
    popq %rbp
    retq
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
    addq %rbx, %rcx
    jmp lpu_go__miss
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
    xorl %r11d, %r11d
    xorl %r9d, %r9d
lpu_subset__p:
    cmpq %r8, %r9
    je lpu_subset__test
    movl 4(%rdi,%r9,4), %edx
    xorl %ecx, %ecx
lpu_subset__d:
    cmpq %r10, %rcx
    je lpu_subset__next
    cmpl %edx, 0(%rbx,%rcx,4)
    je lpu_subset__bit
    addq $1, %rcx
    jmp lpu_subset__d
lpu_subset__bit:
    movl $1, %eax
    shlq %cl, %rax
    orq %rax, %r11
lpu_subset__next:
    addq $1, %r9
    jmp lpu_subset__p
lpu_subset__test:
    orq %r11, %rsi
    xorl %eax, %eax
    cmpq %r11, %rsi
    sete %al
    retq
.size lpu_subset, .-lpu_subset
