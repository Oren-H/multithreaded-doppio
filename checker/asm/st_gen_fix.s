# @function st_gen_fix st_gen_fix0
.text
.globl st_gen_fix
.type st_gen_fix, @function
st_gen_fix:
    movabsq $11400714819323198485, %r10
    movq %rdx, %rax
    imulq %r10, %rax
    xorq %rsi, %rax
    xorb %dil, %al
    imulq %r10, %rax
    movq %rax, %r10
    shrq $32, %r10
    andl $2147483647, %r10d
    movzbl 3704(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %rcx
st_gen_fix__probe:
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    je st_gen_fix__tag
st_gen_fix__chk:
    testq %r11, %r11
    je st_gen_fix__miss
st_gen_fix__next:
    addl $536870912, %r8d
    jb st_gen_fix__far
st_gen_fix__on:
    addq $8, %rax
    andq 328(%r14), %rax
st_gen_fix__look:
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    jne st_gen_fix__chk
st_gen_fix__tag:
    shrq $32, %r11
    cmpb %dil, 0(%r15,%r11,4)
    jne st_gen_fix__chk
    cmpq %rsi, 8(%r15,%r11,4)
    jne st_gen_fix__chk
    testq %r9, %r9
    je st_gen_fix__hit
    cmpq %rdx, 24(%r15,%r11,4)
    jne st_gen_fix__chk
st_gen_fix__hit:
    movl %r11d, %eax
    retq
st_gen_fix__miss:
    andl $15, %r8d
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
    jne st_gen_fix__done
    movq %rdx, 24(%r15,%r9,4)
st_gen_fix__done:
    movl %r9d, %eax
    retq
st_gen_fix__far:
    cmpl $1040, %r8d
    jae st_gen_fix__on
    addl $16, %r8d
    movl %r8d, %eax
    shrl $4, %eax
    addq %rdx, %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %r11
    shrq $32, %r11
    xorq %r11, %rax
    addq %rsi, %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %r11
    shrq $32, %r11
    xorq %r11, %rax
    movabsq $11400714819323198485, %r11
    imulq %r11, %rax
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %rcx
    jmp st_gen_fix__look
.size st_gen_fix, .-st_gen_fix
.globl st_gen_fix0
.type st_gen_fix0, @function
st_gen_fix0:
    movabsq $11400714819323198485, %r10
    movq %rsi, %rax
    xorb %dil, %al
    imulq %r10, %rax
    movq %rax, %r10
    shrq $32, %r10
    andl $2147483647, %r10d
    movzbl 3704(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %rcx
st_gen_fix0__probe:
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    je st_gen_fix0__tag
st_gen_fix0__chk:
    testq %r11, %r11
    je st_gen_fix0__miss
st_gen_fix0__next:
    addl $536870912, %r8d
    jb st_gen_fix0__far
st_gen_fix0__on:
    addq $8, %rax
    andq 328(%r14), %rax
st_gen_fix0__look:
    movq (%rcx,%rax), %r11
    cmpl %r10d, %r11d
    jne st_gen_fix0__chk
st_gen_fix0__tag:
    shrq $32, %r11
    cmpb %dil, 0(%r15,%r11,4)
    jne st_gen_fix0__chk
    cmpq %rsi, 8(%r15,%r11,4)
    jne st_gen_fix0__chk
st_gen_fix0__hit:
    movl %r11d, %eax
    retq
st_gen_fix0__miss:
    andl $15, %r8d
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
    jne st_gen_fix0__done
    movq $0, 24(%r15,%r9,4)
st_gen_fix0__done:
    movl %r9d, %eax
    retq
st_gen_fix0__far:
    cmpl $1040, %r8d
    jae st_gen_fix0__on
    addl $16, %r8d
    movl %r8d, %eax
    shrl $4, %eax
    imulq $-1640531535, %rax, %rax
    movq %rax, %r11
    shrq $32, %r11
    xorq %r11, %rax
    addq %rsi, %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %r11
    shrq $32, %r11
    xorq %r11, %rax
    movabsq $11400714819323198485, %r11
    imulq %r11, %rax
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %rcx
    jmp st_gen_fix0__look
.size st_gen_fix0, .-st_gen_fix0
