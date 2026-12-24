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
    leaq 1(%rcx), %r9
    andq $-2, %r9
    leaq (%r9,%rdx,2), %r8
    cmpq 80(%r14), %r8
    ja cl_exhausted
    movl $0, (%r15,%rcx,4)
    movl $520, 4(%r15,%rcx,4)
    movabsq $11400714819323198485, %r10
    movl $21, %eax
    imulq %r10, %rax
    xorq %rsi, %rax
    imulq %r10, %rax
    movq %rsi, %r8
    shrq %r8
    xorl %ecx, %ecx
    testq %r8, %r8
    je st_mk_llist__hodd
st_mk_llist__hash:
    xorq (%rdi,%rcx,8), %rax
    imulq %r10, %rax
    addq $1, %rcx
    cmpq %r8, %rcx
    jb st_mk_llist__hash
st_mk_llist__hodd:
    testq $1, %rsi
    je st_mk_llist__hashed
    movl (%rdi,%rcx,8), %r11d
    xorq %r11, %rax
    imulq %r10, %rax
st_mk_llist__hashed:
    movq %rax, %r10
    shrq $32, %r10
    orl $-2147483648, %r10d
    movzbl 3704(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %r8
st_mk_llist__probe:
    movq (%r8,%rax), %r11
    cmpl %r10d, %r11d
    je st_mk_llist__tag
st_mk_llist__chk:
    testq %r11, %r11
    je st_mk_llist__miss
st_mk_llist__next:
    movq 72(%r14), %r9
    subl $1, 4(%r15,%r9,4)
    testb $7, 4(%r15,%r9,4)
    je st_mk_llist__far
st_mk_llist__on:
    addq $8, %rax
    andq 328(%r14), %rax
st_mk_llist__look:
    movq (%r8,%rax), %r11
    cmpl %r10d, %r11d
    jne st_mk_llist__chk
st_mk_llist__tag:
    shrq $32, %r11
    cmpb $21, 0(%r15,%r11,4)
    jne st_mk_llist__next
    leaq (%r15,%r11,4), %r11
    cmpq %rsi, 8(%r11)
    jne st_mk_llist__next
    movq %rsi, %r9
    shrq %r9
    xorl %ecx, %ecx
    testq %r9, %r9
    je st_mk_llist__codd
st_mk_llist__cmp:
    movq (%rdi,%rcx,8), %rdx
    cmpq %rdx, 16(%r11,%rcx,8)
    jne st_mk_llist__next
    addq $1, %rcx
    cmpq %r9, %rcx
    jb st_mk_llist__cmp
st_mk_llist__codd:
    testq $1, %rsi
    je st_mk_llist__hit
    movl (%rdi,%rcx,8), %edx
    cmpq %rdx, 16(%r11,%rcx,8)
    jne st_mk_llist__next
st_mk_llist__hit:
    movl 4(%r8,%rax), %eax
    retq
st_mk_llist__miss:
    movq 72(%r14), %rcx
    leaq 1(%rcx), %r9
    andq $-2, %r9
    movq %r9, 72(%r14)
    movq 344(%r14), %rcx
    cmpq 352(%r14), %rcx
    jae cl_exhausted
    addq $1, %rcx
    movq %rcx, 344(%r14)
    leaq (%r15,%r9,4), %r11
    movq %rsi, 8(%r11)
    movq %rsi, %r9
    shrq %r9
    xorl %ecx, %ecx
    testq %r9, %r9
    je st_mk_llist__modd
st_mk_llist__mcp:
    movq (%rdi,%rcx,8), %rdx
    movq %rdx, 16(%r11,%rcx,8)
    addq $1, %rcx
    cmpq %r9, %rcx
    jb st_mk_llist__mcp
st_mk_llist__modd:
    testq $1, %rsi
    je st_mk_llist__mflags
    movl (%rdi,%rcx,8), %edx
    movq %rdx, 16(%r11,%rcx,8)
st_mk_llist__mflags:
    xorl %edx, %edx
    xorl %ecx, %ecx
    testq %rsi, %rsi
    je st_mk_llist__mhdr
st_mk_llist__mor:
    movl (%rdi,%rcx,4), %r9d
    orl 0(%r15,%r9,4), %edx
    addq $1, %rcx
    cmpq %rsi, %rcx
    jb st_mk_llist__mor
st_mk_llist__mhdr:
    andl $512, %edx
    orl $1045, %edx
    movl %edx, 0(%r11)
    movl %r10d, 4(%r11)
    movq 72(%r14), %rdx
    movq %rdx, %rcx
    shlq $32, %rcx
    orq %r10, %rcx
    movq %rcx, (%r8,%rax)
    leaq 1(%rsi), %rcx
    shrq %rcx
    leaq 2(%rcx), %rcx
    leaq (%rdx,%rcx,2), %rcx
    movq %rcx, 72(%r14)
    movl %edx, %eax
    retq
st_mk_llist__far:
    cmpl $512, 4(%r15,%r9,4)
    ja st_mk_llist__on
    movl $520, %eax
    subl 4(%r15,%r9,4), %eax
    shrl $3, %eax
    addq %rsi, %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %rdx
    shrq $32, %rdx
    xorq %rdx, %rax
    movq %rsi, %r11
    shrq %r11
    xorl %ecx, %ecx
    testq %r11, %r11
    je st_mk_llist__fodd
st_mk_llist__two:
    addq (%rdi,%rcx,8), %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %rdx
    shrq $32, %rdx
    xorq %rdx, %rax
    addq $1, %rcx
    cmpq %r11, %rcx
    jb st_mk_llist__two
st_mk_llist__fodd:
    testq $1, %rsi
    je st_mk_llist__fall
    movl (%rdi,%rcx,8), %r11d
    addq %r11, %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %rdx
    shrq $32, %rdx
    xorq %rdx, %rax
st_mk_llist__fall:
    movabsq $11400714819323198485, %rdx
    imulq %rdx, %rax
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    jmp st_mk_llist__look
.size st_mk_llist, .-st_mk_llist
