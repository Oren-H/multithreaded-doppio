# @function st_mk_lsucc
.text
.globl st_mk_lsucc
.type st_mk_lsucc, @function
st_mk_lsucc:
    movq %rdi, %rsi
    movl 0(%r15,%rdi,4), %edi
    andl $512, %edi
    orl $1041, %edi
    movl $6, %r8d
    jmp st_gen_fix0
.size st_mk_lsucc, .-st_mk_lsucc
