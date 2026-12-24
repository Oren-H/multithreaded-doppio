# @function ctx_back
.text
.globl ctx_back
.type ctx_back, @function
ctx_back:
    cmpl $-1, 3908(%r14)
    jne ctx_back__all
    cmpq $1, 3944(%r14)
    je cl_exhausted
    movl 3640(%r14), %ecx
    cmpl %ecx, 3896(%r14)
    jne ctx_back__all
    movabsq $7114586112, %rcx
    movq (%r14,%rcx), %rcx
    movq %rcx, %rdx
    shrq $32, %rdx
    cmpl %edx, 3904(%r14)
    jne ctx_back__all
    addl $524288, %ecx
    jb ctx_back__all
    cmpl %eax, %ecx
    jae ctx_back__all
    movl %ecx, 3908(%r14)
    jmp ctx_back__go
ctx_back__all:
    movq $3, 96(%r14)
    movl $0, 3908(%r14)
ctx_back__go:
    movq 3920(%r14), %rsp
    addl $65536, 3640(%r14)
    jb ctx_back__wrap
ctx_back__num:
    movl 4016(%r14), %edi
    movq 3992(%r14), %rbx
    movq 4008(%r14), %r12
    movq 4024(%r14), %rbp
    movl 3660(%r14), %ecx
    movl %ecx, 3684(%r14)
    xorl %esi, %esi
    jmp ctx_gn_old
ctx_back__wrap:
    subq $8, %rsp
    callq wk_clear
    addq $8, %rsp
    jmp ctx_back__num
.size ctx_back, .-ctx_back
