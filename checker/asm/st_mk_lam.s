# @function st_mk_lam

.text
.globl st_mk_lam
.type st_mk_lam, @function
st_mk_lam:
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 208(%r14), %ecx
    shrq %cl, %rax
    andq $-4, %rax
    movq 192(%r14), %r8
st_mk_lam__probe:
    movl (%r8,%rax), %ecx
    testl %ecx, %ecx
    je st_mk_lam__miss
    cmpq %rdx, 4(%r15,%rcx,4)
    je st_mk_lam__hit
st_mk_lam__pn:
    addq $4, %rax
    andq 200(%r14), %rax
    movl (%r8,%rax), %ecx
    testl %ecx, %ecx
    je st_mk_lam__miss
    cmpq %rdx, 4(%r15,%rcx,4)
    jne st_mk_lam__pn
st_mk_lam__hit:
    movl %ecx, %eax
    retq
st_mk_lam__miss:
    movl 0(%r15,%rdi,4), %r9d
    movl 0(%r15,%rsi,4), %r10d
    movl %r9d, %ecx
    orl %r10d, %ecx
    andl $3840, %ecx
    movl %r10d, %r11d
    subl $65536, %r11d
    cmovbl %r10d, %r11d
    cmpl $4294901760, %r10d
    cmovael %r10d, %r11d
    cmpl %r9d, %r11d
    cmovbl %r9d, %r11d
    cmpw %r10w, %r9w
    cmovbl %r10d, %r9d
    andl $61440, %r9d
    addw $4096, %r9w
    cmovbl 2360(%r14), %r9d
    leal 6(%rcx,%r9), %ecx
    movw %cx, %r11w
    movq 216(%r14), %r9
    cmpq 224(%r14), %r9
    jae cl_exhausted
    movq 72(%r14), %rcx
    leaq 3(%rcx), %r10
    cmpq 80(%r14), %r10
    ja cl_exhausted
    addq $1, 216(%r14)
    movq %r10, 72(%r14)
    movl %ecx, (%r8,%rax)
    movl %r11d, 0(%r15,%rcx,4)
    movl %edi, 4(%r15,%rcx,4)
    movl %esi, 8(%r15,%rcx,4)
    movl %ecx, %eax
    retq
.size st_mk_lam, .-st_mk_lam
