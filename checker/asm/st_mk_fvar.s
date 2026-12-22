# @function st_mk_fvar
.text
.globl st_mk_fvar
.type st_mk_fvar, @function
st_mk_fvar:
    movq %rdi, %rax
    shrq $32, %rax
    jne cl_exhausted
    shlq $32, %rsi
    orq %rdi, %rsi
    movabsq $11400714819323198485, %r10
    movq %rsi, %rax
    xorq $2, %rax
    imulq %r10, %rax
    movq %rax, %r10
    shrq $32, %r10
    andl $2147483647, %r10d
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %rcx
st_mk_fvar__probe:
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    je st_mk_fvar__tag
st_mk_fvar__chk:
    testq %r11, %r11
    je st_mk_fvar__miss
    addq $8, %rax
    andq 328(%r14), %rax
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    jne st_mk_fvar__chk
st_mk_fvar__tag:
    shrq $32, %r11
    cmpb $2, 0(%r15,%r11,4)
    jne st_mk_fvar__chk
    cmpq %rsi, 8(%r15,%r11,4)
    jne st_mk_fvar__chk
st_mk_fvar__hit:
    movl %r11d, %eax
    retq
st_mk_fvar__miss:
    movq %rsi, %rdx
    shrq $32, %rdx
    movl 0(%r15,%rdx,4), %edx
    andl $1536, %edx
    orl $4354, %edx
    xorl %r11d, %r11d
    movl $2048, %r9d
    cmpq $8, %rdi
    cmovael %r9d, %r11d
    orl %r11d, %edx
    movl %edx, %edi
    movl $6, %r8d
st_mk_fvar__mmiss:
    movq 344(%r14), %r11
    cmpq 352(%r14), %r11
    jae cl_exhausted
    movq 72(%r14), %r9
    leaq 1(%r9,%r8), %r11
    andq $-2, %r11
    cmpq 80(%r14), %r11
    ja cl_exhausted
    movl $0, (%r15,%r9,4)
    addq $1, %r9
    andq $-2, %r9
    addq $1, 344(%r14)
    movq %r11, 72(%r14)
    movq %r9, %r11
    shlq $32, %r11
    orq %r10, %r11
    movq %r11, (%rcx,%rax)
    shlq $32, %r10
    orq %r10, %rdi
    movq %rdi, 0(%r15,%r9,4)
    movq %rsi, 8(%r15,%r9,4)
    movq $0, 16(%r15,%r9,4)
    cmpq $8, %r8
    jne st_mk_fvar__mdone
    movq $0, 24(%r15,%r9,4)
st_mk_fvar__mdone:
    movl %r9d, %eax
    retq
.size st_mk_fvar, .-st_mk_fvar
