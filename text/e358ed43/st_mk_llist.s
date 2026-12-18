# @function st_mk_llist

.text
.globl st_mk_llist
.type st_mk_llist, @function
st_mk_llist:
    movq %rsi, %rax
    shrq $32, %rax
    jne cl_exhausted
    leaq 1(%rsi), %rcx
    shrq %rcx
    leaq 2(%rcx), %rdx
    movq 72(%r14), %rcx
    leaq 1(%rcx), %r8
    andq $-2, %r8
    leaq (%r8,%rdx,2), %r9
    cmpq 80(%r14), %r9
    ja cl_exhausted
    movl $0, (%r15,%rcx,4)
    movq %r8, 72(%r14)
    leaq (%r15,%r8,4), %r8
    movq $0, -8(%r8,%rdx,8)
    movq %rsi, 8(%r8)
    xorl %eax, %eax
    xorl %r9d, %r9d
    testq %rsi, %rsi
    je st_mk_llist__hdr
st_mk_llist__loop:
    movl (%rdi,%rax,4), %r10d
    orl 0(%r15,%r10,4), %r9d
    movl %r10d, 16(%r8,%rax,4)
    addq $1, %rax
    cmpq %rsi, %rax
    jb st_mk_llist__loop
st_mk_llist__hdr:
    andl $512, %r9d
    orl $1045, %r9d
    movq %r9, 0(%r8)
    movq %rdx, %rdi
    xorl %esi, %esi
    jmp st_gen_var
.size st_mk_llist, .-st_mk_llist
