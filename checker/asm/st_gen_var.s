# @function st_gen_var
.text
.globl st_gen_var
.type st_gen_var, @function
st_gen_var:
    addq %rsi, %rdi
    movq 72(%r14), %r9
    leaq (%r15,%r9,4), %r9
    movabsq $11400714819323198485, %r10
    movzbl 0(%r9,%rsi,8), %eax
    imulq %r10, %rax
    xorq 8(%r9,%rsi,8), %rax
    imulq %r10, %rax
    leaq 2(%rsi), %rcx
    cmpq %rdi, %rcx
    jae st_gen_var__hashed
    cmpq $16, %rdi
    jae st_gen_var__long
st_gen_var__hash:
    xorq (%r9,%rcx,8), %rax
    imulq %r10, %rax
    addq $1, %rcx
    cmpq %rdi, %rcx
    jb st_gen_var__hash
st_gen_var__hashed:
    movq %rax, %r10
    shrq $32, %r10
    orl $-2147483648, %r10d
    movzbl 3704(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %r8
    movl $520, 4(%r9)
st_gen_var__probe:
    movq (%r8,%rax), %r11
    cmpl %r10d, %r11d
    je st_gen_var__tag
st_gen_var__chk:
    testq %r11, %r11
    je st_gen_var__miss
st_gen_var__next:
    subl $1, 4(%r9)
    testb $7, 4(%r9)
    je st_gen_var__far
st_gen_var__on:
    addq $8, %rax
    andq 328(%r14), %rax
st_gen_var__look:
    movq (%r8,%rax), %r11
    cmpl %r10d, %r11d
    jne st_gen_var__chk
st_gen_var__tag:
    shrq $32, %r11
    movzbl 0(%r9), %ecx
    cmpb %cl, 0(%r15,%r11,4)
    jne st_gen_var__next
    leaq (%r15,%r11,4), %r11
    movq 8(%r11,%rsi,8), %rdx
    cmpq %rdx, 8(%r9,%rsi,8)
    jne st_gen_var__next
    leaq 2(%rsi), %rcx
    cmpq %rdi, %rcx
    jae st_gen_var__hit
    cmpq $16, %rdi
    jae st_gen_var__clong
st_gen_var__cmp:
    movq (%r11,%rcx,8), %rdx
    cmpq %rdx, (%r9,%rcx,8)
    jne st_gen_var__next
    addq $1, %rcx
    cmpq %rdi, %rcx
    jb st_gen_var__cmp
st_gen_var__hit:
    movl 4(%r8,%rax), %eax
    retq
st_gen_var__miss:
    movq 344(%r14), %rcx
    cmpq 352(%r14), %rcx
    jae cl_exhausted
    addq $1, %rcx
    movq %rcx, 344(%r14)
    movl %r10d, 4(%r9)
    movq 72(%r14), %rdx
    movq %rdx, %rcx
    shlq $32, %rcx
    orq %r10, %rcx
    movq %rcx, (%r8,%rax)
    leaq (%rdx,%rdi,2), %rcx
    movq %rcx, 72(%r14)
    movl %edx, %eax
    retq
st_gen_var__far:
    cmpl $512, 4(%r9)
    ja st_gen_var__on
    movl $520, %eax
    subl 4(%r9), %eax
    shrl $3, %eax
    leaq 1(%rsi), %rcx
st_gen_var__two:
    addq (%r9,%rcx,8), %rax
    imulq $-1640531535, %rax, %rax
    movq %rax, %rdx
    shrq $32, %rdx
    xorq %rdx, %rax
    addq $1, %rcx
    cmpq %rdi, %rcx
    jb st_gen_var__two
    movabsq $11400714819323198485, %rdx
    imulq %rdx, %rax
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    jmp st_gen_var__look
st_gen_var__long:
    movq %r10, %rdx
    movq %r10, %r8
    movq %r10, %r11
    subq $4, %rdi
st_gen_var__hash4:
    xorq (%r9,%rcx,8), %rax
    imulq %r10, %rax
    xorq 8(%r9,%rcx,8), %rdx
    imulq %r10, %rdx
    xorq 16(%r9,%rcx,8), %r8
    imulq %r10, %r8
    xorq 24(%r9,%rcx,8), %r11
    imulq %r10, %r11
    addq $4, %rcx
    cmpq %rdi, %rcx
    jbe st_gen_var__hash4
    addq $4, %rdi
    xorq %rdx, %rax
    imulq %r10, %rax
    xorq %r8, %rax
    imulq %r10, %rax
    xorq %r11, %rax
    imulq %r10, %rax
    cmpq %rdi, %rcx
    jb st_gen_var__hash
    jmp st_gen_var__hashed
st_gen_var__clong:
    movq (%r11,%rcx,8), %rdx
    cmpq %rdx, (%r9,%rcx,8)
    jne st_gen_var__next
    movq 8(%r11,%rcx,8), %rdx
    cmpq %rdx, 8(%r9,%rcx,8)
    jne st_gen_var__next
    movq 16(%r11,%rcx,8), %rdx
    cmpq %rdx, 16(%r9,%rcx,8)
    jne st_gen_var__next
    movq 24(%r11,%rcx,8), %rdx
    cmpq %rdx, 24(%r9,%rcx,8)
    jne st_gen_var__next
    addq $4, %rcx
    leaq 4(%rcx), %rdx
    cmpq %rdi, %rdx
    jbe st_gen_var__clong
    cmpq %rdi, %rcx
    jb st_gen_var__cmp
    jmp st_gen_var__hit
.size st_gen_var, .-st_gen_var
