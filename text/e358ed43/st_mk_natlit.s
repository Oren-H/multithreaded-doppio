# @function st_mk_natlit

.text
.globl st_mk_natlit
.type st_mk_natlit, @function
st_mk_natlit:
    movq %rdi, %rsi
    movl $4105, %edi
    testb $1, 704(%r14)
    jne st_mk_natlit__res
    orl $1024, %edi
st_mk_natlit__res:
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_natlit, .-st_mk_natlit
