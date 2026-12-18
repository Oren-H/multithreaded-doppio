# @function st_mk_lzero

.text
.globl st_mk_lzero
.type st_mk_lzero, @function
st_mk_lzero:
    movl $1040, %edi
    xorl %esi, %esi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_lzero, .-st_mk_lzero
