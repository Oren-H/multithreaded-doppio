# @function ib_name_nodup

.text
.globl ib_name_nodup
.type ib_name_nodup, @function
ib_name_nodup:
    subq $8, %rsp
    movq %rdi, %r8
    movq %rsi, %r9
ib_name_nodup__loop:
    cmpq $1, %r9
    jbe ib_name_nodup__yes
    movl (%r8), %edx
    leaq 4(%r8), %rdi
    leaq -1(%r9), %rsi
    callq lps_has
    testl %eax, %eax
    jne ib_name_nodup__no
    addq $4, %r8
    subq $1, %r9
    jmp ib_name_nodup__loop
ib_name_nodup__yes:
    movl $1, %eax
    addq $8, %rsp
    retq
ib_name_nodup__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq
.size ib_name_nodup, .-ib_name_nodup
