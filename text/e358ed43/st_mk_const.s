# @function st_mk_const

.text
.globl st_mk_const
.type st_mk_const, @function
st_mk_const:
    movl 0(%r15,%rsi,4), %eax
    andl $512, %eax
    cmpl $0, 16(%r15,%rdi,4)
    jne st_mk_const__res
    orl $1024, %eax
st_mk_const__res:
    orl $4100, %eax
    shlq $32, %rsi
    orq %rdi, %rsi
    movl %eax, %edi
    xorl %edx, %edx
    movl $8, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_const, .-st_mk_const
