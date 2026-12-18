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
    cmpl %edi, 4(%r15,%rax,4)
    jne st_mk_app__pe0
    cmpl %esi, 8(%r15,%rax,4)
    je st_mk_app__hit
st_mk_app__pe0:
    testl %eax, %eax
    je st_mk_app__miss
st_mk_app__step:
    addq $1, %rdx
    andq 2304(%r14), %rdx
    movl (%r8,%rdx,4), %eax
    cmpl %edi, 4(%r15,%rax,4)
    jne st_mk_app__pe
    cmpl %esi, 8(%r15,%rax,4)
    je st_mk_app__hit
st_mk_app__pe:
    testl %eax, %eax
    jne st_mk_app__step
st_mk_app__miss:
    movl 0(%r15,%rdi,4), %edi
    movl 0(%r15,%rsi,4), %esi
    movl %edi, %r11d
    orl %esi, %r11d
    andl $1792, %r11d
    movl %edi, %ecx
    cmpl %esi, %edi
    cmovbl %esi, %ecx
    andl $4294901760, %ecx
    cmpw %si, %di
    cmovbl %esi, %edi
    andl $61440, %edi
    addl $4096, %edi
    cmpl $61440, %edi
    cmoval 2360(%r14), %edi
    orl %ecx, %r11d
    leal 5(%r11,%rdi), %r11d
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
    movl %r9d, 4(%r15,%rax,4)
    shrq $32, %r9
    movl %r9d, 8(%r15,%rax,4)
st_mk_app__hit:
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
    cmpl %esi, 4(%r15,%rax,4)
    jne st_mk_app_swk__pe
    cmpl %edi, 8(%r15,%rax,4)
    je st_mk_app_swk__hit
st_mk_app_swk__pe:
    testl %eax, %eax
    jne st_mk_app_swk__step
st_mk_app_swk__miss:
    movl 0(%r15,%rsi,4), %esi
    movl 0(%r15,%rdi,4), %edi
    movl %esi, %r11d
    orl %edi, %r11d
    andl $1792, %r11d
    movl %esi, %ecx
    cmpl %edi, %esi
    cmovbl %edi, %ecx
    andl $4294901760, %ecx
    cmpw %di, %si
    cmovbl %edi, %esi
    andl $61440, %esi
    addl $4096, %esi
    cmpl $61440, %esi
    cmoval 2360(%r14), %esi
    orl %ecx, %r11d
    leal 5(%r11,%rsi), %r11d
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
    movl %r9d, 4(%r15,%rax,4)
    shrq $32, %r9
    movl %r9d, 8(%r15,%rax,4)
st_mk_app_swk__hit:
    retq
.size st_mk_app_swk, .-st_mk_app_swk
