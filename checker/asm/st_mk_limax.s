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
    movl $6, %r8d
    jmp st_gen_fix0
.size st_mk_limax, .-st_mk_limax
