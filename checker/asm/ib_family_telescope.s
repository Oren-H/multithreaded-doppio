# @function ib_family_telescope

.text
.globl ib_family_telescope
.type ib_family_telescope, @function
ib_family_telescope:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl 16(%rdi), %ebx
    movl 24(%rdi), %ebp
    movl 28(%rdi), %eax
    addq %rax, %rbp
    movq 944(%r14), %r12
    movl %ebx, %edi
    callq ib_pi_result
    cmpb $3, 0(%r15,%rax,4)
    je ib_family_telescope__stored
    movl %ebx, %edi
    movq %rbp, %rsi
    xorl %edx, %edx
    callq ib_whnf_tele
    movq %rdx, %rbx
    movl %eax, %edi
    callq st_mk_sort
    movq %rbx, %rdi
    movq %rbp, %rsi
    xorl %edx, %edx
    movl %eax, %ecx
    callq ib_close_tele
    movq %r12, 944(%r14)
    jmp ib_family_telescope__out
ib_family_telescope__stored:
    movl %ebx, %eax
ib_family_telescope__out:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_family_telescope, .-ib_family_telescope
