# @function cap_bvar_sweep

.text
.globl cap_bvar_sweep
.type cap_bvar_sweep, @function
cap_bvar_sweep:
    movq 384(%r14), %r8
    movq 2048(%r14), %r9
    xorl %ecx, %ecx
cap_bvar_sweep__loop:
    movl (%r8,%rcx,4), %eax
    cmpq %r9, %rax
    jb cap_bvar_sweep__next
    movl $0, (%r8,%rcx,4)
cap_bvar_sweep__next:
    addq $1, %rcx
    cmpq $65536, %rcx
    jne cap_bvar_sweep__loop
    retq
.size cap_bvar_sweep, .-cap_bvar_sweep
