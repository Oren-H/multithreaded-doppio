# @function st_mk_nnum

.text
.globl st_mk_nnum
.type st_mk_nnum, @function
st_mk_nnum:
    movq %rsi, %rdx
    movq %rdi, %rsi
    movl $1050, %edi
    movl $8, %r8d
    movq $-1, %r9
    jmp st_gen_fix
.size st_mk_nnum, .-st_mk_nnum
