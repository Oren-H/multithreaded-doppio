# @function st_mk_app st_mk_app_swk

.text
.globl st_mk_app
.type st_mk_app, @function

st_mk_app:
    movq %rsi, %r9
    shlq $32, %r9
    orq %rdi, %r9
    movabsq $11400714819323198485, %rax
    imulq %r9, %rax
    mulq 2320(%r14)
    movq 128(%r14), %r8
st_mk_app__probe:
    movl (%r8,%rdx,4), %eax
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app__hit
st_mk_app__step:
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
st_mk_app__pe:
    testl %eax, %eax
    je st_mk_app__miss
    cmpq %r9, 4(%r15,%rax,4)
    jne st_mk_app__step
st_mk_app__hit:
    retq
st_mk_app__miss:
    movl 0(%r15,%rdi,4), %edi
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
    movq 152(%r14), %rcx
    cmpq 160(%r14), %rcx
    jae cl_exhausted
    movq 72(%r14), %rax
    leaq 3(%rax), %r10
    cmpq 80(%r14), %r10
    ja cl_exhausted
    addq $1, 152(%r14)
    movq %r10, 72(%r14)
    movl %eax, (%r8,%rdx,4)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
    retq
.size st_mk_app, .-st_mk_app
.globl st_mk_app_swk
.type st_mk_app_swk, @function
st_mk_app_swk:
    testl %eax, %eax
    je st_mk_app_swk__miss
st_mk_app_swk__step:
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    cmpq %r9, 4(%r15,%rax,4)
    je st_mk_app_swk__hit
st_mk_app_swk__pe:
    testl %eax, %eax
    jne st_mk_app_swk__step
st_mk_app_swk__miss:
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
    movq 152(%r14), %rcx
    cmpq 160(%r14), %rcx
    jae cl_exhausted
    movq 72(%r14), %rax
    leaq 3(%rax), %r10
    cmpq 80(%r14), %r10
    ja cl_exhausted
    addq $1, 152(%r14)
    movq %r10, 72(%r14)
    movl %eax, (%r8,%rdx,4)
    movl %r11d, 0(%r15,%rax,4)
    movq %r9, 4(%r15,%rax,4)
st_mk_app_swk__hit:
    retq
.size st_mk_app_swk, .-st_mk_app_swk
