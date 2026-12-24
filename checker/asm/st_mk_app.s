# @function st_mk_app st_mk_app_swk st_mk_app_new
.text
.globl st_mk_app
.type st_mk_app, @function
st_mk_app:
    movl %edi, %ecx
    cmpl %esi, %ecx
    cmovbl %esi, %ecx
    shlq $32, %rsi
    leaq (%rsi,%rdi), %r9
    leaq 3(%rcx), %rcx
    cmpq 72(%r14), %rcx
    je st_mk_app_new
    cmpq %r9, 4(%r15,%rcx,4)
    je st_mk_app__nbeh
st_mk_app__ntab:
    movabsq $21474836484, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
st_mk_app__probe:
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app__hit
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app__hit
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app__hit
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app__hit
    jmp st_app_far
st_mk_app__hit:
    retq
st_mk_app__miss:
    movl 0(%r15,%rdi,4), %edi
    shrq $32, %rsi
    movl 0(%r15,%rsi,4), %r10d
    movl %edi, %ecx
    orl %r10d, %ecx
    andl $3840, %ecx
    movl %edi, %r11d
    cmpl %r10d, %edi
    cmovbl %r10d, %r11d
    cmpw %r10w, %di
    cmovbl %r10d, %edi
    andl $61440, %edi
    addw $4096, %di
    cmovbl 2360(%r14), %edi
    leal 5(%rcx,%rdi), %ecx
    movw %cx, %r11w
    subq $1, 152(%r14)
    jb cl_exhausted
    movq 72(%r14), %rax
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %eax, (%r8,%rdx,4)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    retq
st_mk_app__nbeh:
    cmpb $5, -12(%r15,%rcx,4)
    jne st_mk_app__nbeho
st_mk_app__nbehk:
    cmpb $5, 0(%r15,%rcx,4)
    jne st_mk_app__ntab
    movl %ecx, %eax
    retq
st_mk_app__nbeho:
    movzbl -12(%r15,%rcx,4), %eax
    subl $6, %eax
    cmpl $1, %eax
    ja st_mk_app__ntab
    jmp st_mk_app__nbehk
    movabsq $0, %rax
    movabsq $0, %rax
    xorl %eax, %eax
    xorl %eax, %eax
.size st_mk_app, .-st_mk_app
.globl st_mk_app_swk
.type st_mk_app_swk, @function
st_mk_app_swk:
    testl %eax, %eax
    je st_mk_app_swk__miss
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app_swk__hit
    testl %eax, %eax
    je st_mk_app_swk__miss
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app_swk__hit
    testl %eax, %eax
    je st_mk_app_swk__miss
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app_swk__hit
    testl %eax, %eax
    je st_mk_app_swk__miss
    jmp st_app_far
st_mk_app_swk__miss:
    movl %r9d, %esi
    movq %r9, %rdi
    shrq $32, %rdi
    movl 0(%r15,%rsi,4), %esi
    movl 0(%r15,%rdi,4), %r10d
    movl %esi, %ecx
    orl %r10d, %ecx
    andl $3840, %ecx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rcx,%rsi), %ecx
    movw %cx, %r11w
    subq $1, 152(%r14)
    jb cl_exhausted
    movq 72(%r14), %rax
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %eax, (%r8,%rdx,4)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
st_mk_app_swk__hit:
    retq
    movabsq $0, %rax
    xorl %eax, %eax
.size st_mk_app_swk, .-st_mk_app_swk
.globl st_mk_app_new
.type st_mk_app_new, @function
st_mk_app_new:
    movl %r9d, %esi
    movq %r9, %rdi
    shrq $32, %rdi
    movl 0(%r15,%rsi,4), %esi
    movl 0(%r15,%rdi,4), %r10d
    movl %esi, %ecx
    orl %r10d, %ecx
    andl $3840, %ecx
    movl %esi, %r11d
    cmpl %r10d, %esi
    cmovbl %r10d, %r11d
    cmpw %r10w, %si
    cmovbl %r10d, %esi
    andl $61440, %esi
    addw $4096, %si
    cmovbl 2360(%r14), %esi
    leal 5(%rcx,%rsi), %ecx
    movw %cx, %r11w
    movq 72(%r14), %rax
    cmpq 88(%r14), %rax
    ja cl_exhausted
    addq $3, 72(%r14)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    retq
.size st_mk_app_new, .-st_mk_app_new
