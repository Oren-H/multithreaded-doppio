# @function walk_wrap

.text
.globl walk_wrap
.type walk_wrap, @function
walk_wrap:
    movq 928(%r14), %rax
    movl $16, %r11d
    imulq $1048576, %r11, %r11
    xorl %r10d, %r10d
walk_wrap__loop:
    movl $0, 8(%rax,%r10)
    addq $16, %r10
    cmpq %r11, %r10
    jne walk_wrap__loop
    movl $1, 532(%r14)
    movl $1, %eax
    retq
.size walk_wrap, .-walk_wrap
