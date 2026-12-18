# @function st_mk_pi

.text
.globl st_mk_pi
.type st_mk_pi, @function
st_mk_pi:
    movq %rsi, %rdx
    shlq $32, %rdx
    orq %rdi, %rdx
    movabsq $11400714819323198485, %rax
    imulq %rdx, %rax
    movzbl 272(%r14), %ecx
    shrq %cl, %rax
    andq $-4, %rax
    movq 256(%r14), %r8
st_mk_pi__probe:
    movl (%r8,%rax), %ecx
    testl %ecx, %ecx
    je st_mk_pi__miss
    cmpl %edi, 4(%r15,%rcx,4)
    jne st_mk_pi__pn
    cmpl %esi, 8(%r15,%rcx,4)
    je st_mk_pi__hit
st_mk_pi__pn:
    addq $4, %rax
    andq 264(%r14), %rax
    jmp st_mk_pi__probe
st_mk_pi__hit:
    movl %ecx, %eax
    retq
st_mk_pi__miss:
    movl 0(%r15,%rdi,4), %edi
    movl 0(%r15,%rsi,4), %esi
    movl %edi, %r11d
    orl %esi, %r11d
    andl $1792, %r11d
    movl %esi, %r10d
    andl $4294901760, %r10d
    movl %r10d, %r9d
    subl $65536, %r9d
    cmovbl %r10d, %r9d
    cmpl $4294901760, %r10d
    cmovel %r10d, %r9d
    movl %edi, %r10d
    andl $4294901760, %r10d
    cmpl %r10d, %r9d
    cmovbl %r10d, %r9d
    orl %r9d, %r11d
    andl $61440, %edi
    andl $61440, %esi
    cmpl %esi, %edi
    cmovbl %esi, %edi
    addl $4096, %edi
    movl $61440, %r9d
    cmpl %r9d, %edi
    cmoval %r9d, %edi
    orl %edi, %r11d
    orl $7, %r11d
    movq 280(%r14), %r9
    cmpq 288(%r14), %r9
    jae cl_exhausted
    movq 72(%r14), %rcx
    leaq 3(%rcx), %r10
    cmpq 80(%r14), %r10
    ja cl_exhausted
    addq $1, %r9
    movq %r9, 280(%r14)
    movq %r10, 72(%r14)
    movl %ecx, (%r8,%rax)
    movl %r11d, 0(%r15,%rcx,4)
    movl %edx, 4(%r15,%rcx,4)
    shrq $32, %rdx
    movl %edx, 8(%r15,%rcx,4)
    movl %ecx, %eax
    retq
.size st_mk_pi, .-st_mk_pi
