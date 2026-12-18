# @function st_mk_fvar

.text
.globl st_mk_fvar
.type st_mk_fvar, @function
st_mk_fvar:
    movq %rdi, %rax
    shrq $32, %rax
    jne cl_exhausted
    movl 0(%r15,%rsi,4), %eax
    andl $1536, %eax
    orl $4354, %eax
    xorl %ecx, %ecx
    movl $2048, %r9d
    cmpq $8, %rdi
    cmovael %r9d, %ecx
    orl %ecx, %eax
    shlq $32, %rsi
    orq %rdi, %rsi
    movl %eax, %edi
    xorl %edx, %edx
    movl $6, %r8d
    xorl %r9d, %r9d
    jmp st_gen_fix
.size st_mk_fvar, .-st_mk_fvar
