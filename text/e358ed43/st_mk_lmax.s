# @function st_mk_lmax

.text
.globl st_mk_lmax
.type st_mk_lmax, @function
st_mk_lmax:
    movl 0(%r15,%rdi,4), %eax
    orl 0(%r15,%rsi,4), %eax
    andl $512, %eax
    orl $1042, %eax
    shlq $32, %rsi
    orq %rdi, %rsi
    movl %eax, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_lmax, .-st_mk_lmax
