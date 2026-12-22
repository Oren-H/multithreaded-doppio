# @function st_mk_lzero
.text
.globl st_mk_lzero
.type st_mk_lzero, @function
st_mk_lzero:
    movl $1040, %edi
    xorl %esi, %esi
    movl $6, %r8d
    jmp st_gen_fix0
.size st_mk_lzero, .-st_mk_lzero
