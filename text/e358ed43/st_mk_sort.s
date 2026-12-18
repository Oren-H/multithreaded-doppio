# @function st_mk_sort

.text
.globl st_mk_sort
.type st_mk_sort, @function
st_mk_sort:
    movq %rdi, %rsi
    movl 0(%r15,%rdi,4), %edi
    andl $512, %edi
    orl $4099, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_sort, .-st_mk_sort
