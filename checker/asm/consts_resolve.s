# @function consts_resolve cr_go cr_go_set cr_find cr_names
.text
.globl consts_resolve
.type consts_resolve, @function
consts_resolve:
    testb $1, 96(%r14)
    jne consts_resolve_b
consts_resolve__door:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %rdi
    xorl %r12d, %r12d
    cmpq $0, 536(%r14)
    sete %r12b
    movl %edi, %edi
    addl $65536, 3640(%r14)
    jb consts_resolve__wrap
consts_resolve__go:
    movl 3908(%r14), %eax
    movl %eax, 3912(%r14)
    movl $0, 3908(%r14)
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq cr_go
    cmpq $0, 3920(%r14)
    je consts_resolve__full
    movl 3912(%r14), %ecx
    movl %ecx, 3908(%r14)
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
consts_resolve__full:
    movl 3912(%r14), %ecx
    movl %ecx, 3908(%r14)
    subq $1, 96(%r14)
    popq %rdi
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    jmp consts_resolve_b
consts_resolve__wrap:
    callq wk_clear
    jmp consts_resolve__go
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    retq
    retq
.size consts_resolve, .-consts_resolve
.globl cr_go
.type cr_go, @function
cr_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    testl $1024, %eax
    je cr_go__one
    cmpb $5, %al
    je cr_go__c3
cr_go__t1:
    cmpb $4, %al
    je cr_go__const
    cmpb $6, %al
    je cr_go__c3
    cmpb $7, %al
    je cr_go__c3
    cmpb $1, %al
    je cr_go__one
    cmpb $3, %al
    je cr_go__one
    cmpb $2, %al
    je cr_go__compound
    cmpb $8, %al
    je cr_go__compound
    cmpb $11, %al
    je cr_go__compound
    cmpb $9, %al
    je cr_go__natlit
    cmpb $10, %al
    je cr_go__strlit
    jmp cl_exhausted
cr_go__one:
    movl $1, %eax
    retq
cr_go__const:
    movl 8(%r15,%rdi,4), %edi
    jmp cr_find
cr_go__natlit:
    movl $8204, %edi
    movl $3, %esi
    jmp cr_names
cr_go__strlit:
    jmp lit_stored
cr_go__compound:
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je cr_go__one
    ja cr_go__over
cr_go__miss:
    pushq %rbp
    shlq $31, %rcx
    leaq (%rcx,%rdi), %rbp
    cmpb $2, %al
    je cr_go__second
    cmpb $11, %al
    je cr_go__proj
    movl 8(%r15,%rdi,4), %edi
    callq cr_go
    testl %eax, %eax
    je cr_go__pop
cr_go__second:
    movl %ebp, %edi
    movl 12(%r15,%rdi,4), %edi
    callq cr_go
    testl %eax, %eax
    je cr_go__pop
    movl %ebp, %edi
    cmpb $8, 0(%r15,%rdi,4)
    jne cr_go__mark
    movl 24(%r15,%rdi,4), %edi
    callq cr_go
    testl %eax, %eax
    je cr_go__pop
    jmp cr_go__mark
cr_go__c3:
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je cr_go__one
    ja cr_go__over3
cr_go__m3:
    pushq %rbp
    shlq $31, %rcx
    leaq (%rcx,%rdi), %rbp
    movl 4(%r15,%rdi,4), %edi
    testl $1024, 0(%r15,%rdi,4)
    je cr_go__k1
    callq cr_go_set
    testl %eax, %eax
    je cr_go__pop
cr_go__k1:
    movl %ebp, %edi
    movl 8(%r15,%rdi,4), %edi
    testl $1024, 0(%r15,%rdi,4)
    je cr_go__mark
    callq cr_go_set
    testl %eax, %eax
    je cr_go__pop
cr_go__mark:
    movl %ebp, %edx
    movq %rbp, %rcx
    sarq $31, %rcx
    andq $-2, %rcx
    movl 3640(%r14), %eax
    shlq $32, %rax
    addq %rax, %rdx
    movl $1, %eax
    movq %rdx, 278921216(%r14,%rcx,8)
    movl %eax, 278921224(%r14,%rcx,8)
cr_go__pop:
    popq %rbp
    retq
cr_go__over:
    callq wk_look
    testl %eax, %eax
    jne cr_go__one
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp cr_go__miss
cr_go__over3:
    callq wk_look
    testl %eax, %eax
    jne cr_go__one
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    jmp cr_go__m3
cr_go__proj:
    movl %ebp, %edi
    movl 8(%r15,%rdi,4), %edi
    callq cr_find
    testl %eax, %eax
    je cr_go__pop
    jmp cr_go__second
    movq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
.size cr_go, .-cr_go
.globl cr_go_set
.type cr_go_set, @function
cr_go_set:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 0(%r15,%rdi,4), %eax
    cmpb $5, %al
    je cr_go__c3
    jmp cr_go__t1
.size cr_go_set, .-cr_go_set
.globl cr_find
.type cr_find, @function
cr_find:
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne cr_find__one
    testq %r12, %r12
    jne cr_find__ret
    subq $8, %rsp
    callq env_find
    addq $8, %rsp
    testq %rax, %rax
    setne %al
    movzbl %al, %eax
cr_find__ret:
    retq
cr_find__one:
    movl $1, %eax
    retq
.size cr_find, .-cr_find
.globl cr_names
.type cr_names, @function
cr_names:
    pushq %rbp
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbp
    movq %rsi, %r13
cr_names__loop:
    movl (%r14,%rbp), %edi
    callq cr_find
    testl %eax, %eax
    je cr_names__done
    addq $4, %rbp
    subq $1, %r13
    jne cr_names__loop
cr_names__done:
    addq $8, %rsp
    popq %r13
    popq %rbp
    retq
.size cr_names, .-cr_names
