# @function str_lit_to_ctor

.text
.globl str_lit_to_ctor
.type str_lit_to_ctor, @function
str_lit_to_ctor:
    pushq %rbx
    pushq %r12
    pushq %r13
    movl %edi, %edi
    movq 8(%r15,%rdi,4), %r12
    leaq 16(%r15,%rdi,4), %rbx
    movl 8536(%r14), %r13d
str_lit_to_ctor__loop:
    testq %r12, %r12
    je str_lit_to_ctor__done
    movzbl -1(%rbx,%r12), %eax
    cmpl $128, %eax
    jb str_lit_to_ctor__one
    movl %eax, %edx
    andl $192, %edx
    cmpl $128, %edx
    jne cl_exhausted
    andl $63, %eax
    cmpq $2, %r12
    jb cl_exhausted
    movzbl -2(%rbx,%r12), %ecx
    movl %ecx, %edx
    andl $224, %edx
    cmpl $192, %edx
    je str_lit_to_ctor__lead2
    movl %ecx, %edx
    andl $192, %edx
    cmpl $128, %edx
    jne cl_exhausted
    andl $63, %ecx
    shll $6, %ecx
    orl %ecx, %eax
    cmpq $3, %r12
    jb cl_exhausted
    movzbl -3(%rbx,%r12), %ecx
    movl %ecx, %edx
    andl $240, %edx
    cmpl $224, %edx
    je str_lit_to_ctor__lead3
    movl %ecx, %edx
    andl $192, %edx
    cmpl $128, %edx
    jne cl_exhausted
    andl $63, %ecx
    shll $12, %ecx
    orl %ecx, %eax
    cmpq $4, %r12
    jb cl_exhausted
    movzbl -4(%rbx,%r12), %ecx
    movl %ecx, %edx
    andl $248, %edx
    cmpl $240, %edx
    jne cl_exhausted
    andl $7, %ecx
    shll $18, %ecx
    orl %ecx, %eax
    subq $4, %r12
    jmp str_lit_to_ctor__mk
str_lit_to_ctor__lead3:
    andl $15, %ecx
    shll $12, %ecx
    orl %ecx, %eax
    subq $3, %r12
    jmp str_lit_to_ctor__mk
str_lit_to_ctor__lead2:
    andl $31, %ecx
    shll $6, %ecx
    orl %ecx, %eax
    subq $2, %r12
    jmp str_lit_to_ctor__mk
str_lit_to_ctor__one:
    subq $1, %r12
str_lit_to_ctor__mk:
    movl %eax, %edi
    callq st_mk_natlit
    movl 8532(%r14), %edi
    movl %eax, %esi
    callq st_mk_app
    movl 8540(%r14), %edi
    movl %eax, %esi
    callq st_mk_app
    movl %eax, %edi
    movl %r13d, %esi
    callq st_mk_app
    movl %eax, %r13d
    jmp str_lit_to_ctor__loop
str_lit_to_ctor__done:
    movl 8524(%r14), %edi
    movl %r13d, %esi
    callq st_mk_app
    popq %r13
    popq %r12
    popq %rbx
    retq
.size str_lit_to_ctor, .-str_lit_to_ctor
