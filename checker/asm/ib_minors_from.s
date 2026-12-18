# @function ib_minors_from

.text
.globl ib_minors_from
.type ib_minors_from, @function
ib_minors_from:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %rbp
    leaq (,%rsi,4), %rdi
    callq ib_alloc
    movq %rax, 0(%rsp)
    movq $0, 8(%rsp)
    xorl %ebx, %ebx
ib_minors_from__loop:
    cmpq %r13, %rbx
    jae ib_minors_from__done
    movl (%r12,%rbx,4), %edi
    callq ib_pi_tele
    movq %rax, 16(%rsp)
    movl %edx, %edi
    callq spine_len
    cmpb $1, (%r15,%rdx,4)
    jne ib_minors_from__next
    cmpq %rbx, %rbp
    jae ib_minors_from__next
    movq %rbx, %rax
    subq %rbp, %rax
    subq $1, %rax
    addq 16(%rsp), %rax
    cmpq 8(%r15,%rdx,4), %rax
    jne ib_minors_from__next
    movq 0(%rsp), %rcx
    movq 8(%rsp), %rax
    movl %ebx, (%rcx,%rax,4)
    addq $1, %rax
    movq %rax, 8(%rsp)
ib_minors_from__next:
    addq $1, %rbx
    jmp ib_minors_from__loop
ib_minors_from__done:
    movq 0(%rsp), %rax
    movq 8(%rsp), %rdx
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_minors_from, .-ib_minors_from
