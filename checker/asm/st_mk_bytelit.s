# @function st_mk_bytelit
.text
.globl st_mk_bytelit
.type st_mk_bytelit, @function
st_mk_bytelit:
    movabsq $4294967296, %rsi
    orq %rdi, %rsi
    movl $4106, %edi
    testb $4, 704(%r14)
    jne st_mk_bytelit__res
    orl $1024, %edi
st_mk_bytelit__res:
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_bytelit, .-st_mk_bytelit
