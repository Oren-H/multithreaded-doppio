# @function st_mk_nstr

.text
.globl st_mk_nstr
.type st_mk_nstr, @function
st_mk_nstr:
    shlq $32, %rsi
    orq %rdi, %rsi
    movl $1049, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_nstr, .-st_mk_nstr
