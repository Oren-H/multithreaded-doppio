# @function st_mk_lparam

.text
.globl st_mk_lparam
.type st_mk_lparam, @function
st_mk_lparam:
    movq %rdi, %rsi
    movl $1556, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_lparam, .-st_mk_lparam
