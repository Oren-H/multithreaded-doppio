# @function st_mk_nanon

.text
.globl st_mk_nanon
.type st_mk_nanon, @function
st_mk_nanon:
    movl $1048, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_nanon, .-st_mk_nanon
