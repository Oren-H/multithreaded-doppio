# @function ib_pi_binders

.text
.globl ib_pi_binders
.type ib_pi_binders, @function
ib_pi_binders:
    movq 944(%r14), %r8
    movq %r8, %r9
ib_pi_binders__loop:
    cmpb $7, 0(%r15,%rdi,4)
    jne ib_pi_binders__done
    movq 952(%r14), %rax
    subq %r9, %rax
    cmpq $4, %rax
    jb cl_exhausted
    movl 4(%r15,%rdi,4), %eax
    movl %eax, (%r9)
    addq $4, %r9
    movl 8(%r15,%rdi,4), %edi
    jmp ib_pi_binders__loop
ib_pi_binders__done:
    movq %r9, %rcx
    subq %r8, %rcx
    shrq $2, %rcx
    movq %r9, %rax
    andq $4, %rax
    addq %rax, %r9
    movq %r9, 944(%r14)
    movl %edi, %eax
    movq %r8, %rdx
    retq
.size ib_pi_binders, .-ib_pi_binders
