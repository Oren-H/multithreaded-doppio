# @function st_mk_strlit

.text
.globl st_mk_strlit
.type st_mk_strlit, @function
st_mk_strlit:
    movq %rdi, %rsi
    movl $4106, %edi
    testb $2, 704(%r14)
    jne st_mk_strlit__res
    orl $1024, %edi
st_mk_strlit__res:
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_strlit, .-st_mk_strlit
