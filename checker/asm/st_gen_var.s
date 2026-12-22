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
    movzbl 336(%r14), %ecx
    shrq %cl, %rax
    andq $-8, %rax
    movq 320(%r14), %r8
st_gen_var__probe:
    movq (%r8,%rax), %r11
    cmpl %r10d, %r11d
    je st_gen_var__tag
st_gen_var__chk:
    testq %r11, %r11
    je st_gen_var__miss
st_gen_var__next:
    addq $8, %rax
    andq 328(%r14), %rax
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
.size st_gen_var, .-st_gen_var
