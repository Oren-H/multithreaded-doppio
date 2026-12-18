# @function st_mk_limax

.text
.globl st_mk_limax
.type st_mk_limax, @function
st_mk_limax:
    movl 0(%r15,%rdi,4), %eax
    orl 0(%r15,%rsi,4), %eax
    andl $512, %eax
    orl $1043, %eax
    shlq $32, %rsi
    orq %rdi, %rsi
    movl %eax, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_limax, .-st_mk_limax
