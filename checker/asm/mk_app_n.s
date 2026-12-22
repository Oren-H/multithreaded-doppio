# @function mk_app_n
.text
.globl mk_app_n
.type mk_app_n, @function
mk_app_n:
    subq %rcx, %rdx
    jae mk_app_n__none
    cmpq $-1, %rdx
    je mk_app_n__one
    cmpq $-2, %rdx
    je mk_app_n__two
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl %edi, %eax
    leaq (%rsi,%rcx,4), %rbx
    movq %rdx, %rbp
mk_app_n__loop:
    movl %eax, %edi
    movl (%rbx,%rbp,4), %esi
    callq st_mk_app
    addq $1, %rbp
    jne mk_app_n__loop
    popq %r12
    popq %rbp
    popq %rbx
mk_app_n__ret:
    retq
mk_app_n__none:
    movl %edi, %eax
    retq
mk_app_n__one:
    movl -4(%rsi,%rcx,4), %esi
    jmp st_mk_app
mk_app_n__two:
    pushq %rbx
    leaq (%rsi,%rcx,4), %rbx
    movl -8(%rbx), %esi
    callq st_mk_app
    movl %eax, %edi
    movl -4(%rbx), %esi
    popq %rbx
    jmp st_mk_app
.size mk_app_n, .-mk_app_n
