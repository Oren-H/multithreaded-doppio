# @function st_mk_bignat
.text
.globl st_mk_bignat
.type st_mk_bignat, @function
st_mk_bignat:
    cmpq $2, %rsi
    jb cl_exhausted
    movq %rsi, %rax
    shrq $32, %rax
    jne cl_exhausted
    cmpq $0, -8(%rdi,%rsi,8)
    je cl_exhausted
    leaq 5(%rsi), %rdx
    movq 72(%r14), %rcx
    leaq 1(%rcx), %r8
    andq $-2, %r8
    leaq (%r8,%rdx,2), %r9
    cmpq 80(%r14), %r9
    ja cl_exhausted
    movl $0, (%r15,%rcx,4)
    movq %r8, 72(%r14)
    leaq 6(%r8), %r9
    leaq (%r15,%r8,4), %r8
    movl $6153, %eax
    testb $1, 704(%r14)
    jne st_mk_bignat__res
    orl $1024, %eax
st_mk_bignat__res:
    movq %rax, 0(%r8)
    movq %r9, 8(%r8)
    movq $0, 16(%r8)
    movq $29, 24(%r8)
    movq %rsi, 32(%r8)
    leaq 40(%r8), %r10
    cmpq %r10, %rdi
    je st_mk_bignat__placed
    xorl %eax, %eax
st_mk_bignat__limbs:
    movq (%rdi,%rax,8), %r10
    movq %r10, 40(%r8,%rax,8)
    addq $1, %rax
    cmpq %rsi, %rax
    jb st_mk_bignat__limbs
st_mk_bignat__placed:
    leaq 2(%rsi), %rdi
    movl $3, %esi
    jmp st_gen_var
.size st_mk_bignat, .-st_mk_bignat
