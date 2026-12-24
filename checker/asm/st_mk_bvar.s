# @function st_mk_bvar
.text
.globl st_mk_bvar
.type st_mk_bvar, @function
st_mk_bvar:
    cmpq $65536, %rdi
    jae cl_exhausted
    movq 384(%r14), %r8
    movl (%r8,%rdi,4), %eax
    testl %eax, %eax
    je st_mk_bvar__miss
    retq
st_mk_bvar__miss:
    movq 72(%r14), %rcx
    leaq 6(%rcx), %r9
    addq $1, %r9
    andq $-2, %r9
    cmpq 80(%r14), %r9
    ja cl_exhausted
    movl $0, (%r15,%rcx,4)
    addq $1, %rcx
    andq $-2, %rcx
    movq %r9, 72(%r14)
    movl %ecx, (%r8,%rdi,4)
    leaq 1(%rdi), %rax
    movl $65535, %edx
    cmpq %rdx, %rax
    cmovaq %rdx, %rax
    shll $16, %eax
    orl $4097, %eax
    movq %rax, 0(%r15,%rcx,4)
    movq %rdi, 8(%r15,%rcx,4)
    xorl %eax, %eax
    subl %edi, %eax
    movl %eax, 4(%r15,%rcx,4)
    movq $0, 16(%r15,%rcx,4)
    movl %ecx, %eax
    retq
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    movabsq $0, %rax
    xorl %eax, %eax
    xorl %eax, %eax
    retq
.size st_mk_bvar, .-st_mk_bvar
