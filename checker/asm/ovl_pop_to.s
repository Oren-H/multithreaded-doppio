# @function ovl_pop_to
.text
.globl ovl_pop_to
.type ovl_pop_to, @function
ovl_pop_to:
    movq 536(%r14), %r9
    cmpq %rdi, %r9
    jbe ovl_pop_to__end
    movq 1448(%r14), %rsi
    movq %r9, %r11
    shlq $4, %r11
    addq 1400(%r14), %r11
ovl_pop_to__loop:
    subq $16, %r11
    subq $1, %r9
    movq (%r11), %r8
    movl 8(%r11), %ecx
    andl $2097151, %ecx
    movq %r8, (%rsi,%rcx,8)
    cmpq %rdi, %r9
    jne ovl_pop_to__loop
    movq %r9, 536(%r14)
    addl $1, 528(%r14)
    movl %r9d, 3888(%r14)
    jmp ovl_pop_end
    movl $0, %eax
    xorl %eax, %eax
ovl_pop_to__end:
    testq %r9, %r9
    jne ovl_pop_to__ret
    movq 1392(%r14), %rax
    movq %rax, 544(%r14)
ovl_pop_to__ret:
    retq
.size ovl_pop_to, .-ovl_pop_to
