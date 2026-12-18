# @function mk_app_n

.text
.globl mk_app_n
.type mk_app_n, @function
mk_app_n:
    movl %edi, %eax
    cmpq %rcx, %rdx
    jae mk_app_n__ret
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsi, %rbx
    movq %rdx, %rbp
    movq %rcx, %r12
mk_app_n__loop:
    movl %eax, %edi
    movl (%rbx,%rbp,4), %esi
    callq st_mk_app
    addq $1, %rbp
    cmpq %r12, %rbp
    jne mk_app_n__loop
    popq %r12
    popq %rbp
    popq %rbx
mk_app_n__ret:
    retq
.size mk_app_n, .-mk_app_n
