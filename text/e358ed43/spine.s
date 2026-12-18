# @function spine_len spine_fill

.text
.globl spine_len
.type spine_len, @function
spine_len:
    movl %edi, %edx
    xorl %eax, %eax
    cmpb $5, 0(%r15,%rdx,4)
    jne spine_len__done
spine_len__loop:
    movl 4(%r15,%rdx,4), %edx
    cmpb $5, 0(%r15,%rdx,4)
    jne spine_len__one
    movl 4(%r15,%rdx,4), %edx
    addq $2, %rax
    cmpb $5, 0(%r15,%rdx,4)
    je spine_len__loop
spine_len__done:
    retq
spine_len__one:
    leaq 1(%rax), %rax
    retq
.size spine_len, .-spine_len
.globl spine_fill
.type spine_fill, @function
spine_fill:
    testq %rdx, %rdx
    je spine_fill__done
spine_fill__loop:
    movl 8(%r15,%rdi,4), %eax
    movl 4(%r15,%rdi,4), %edi
    movl %eax, -4(%rsi,%rdx,4)
    subq $1, %rdx
    jne spine_fill__loop
spine_fill__done:
    retq
.size spine_fill, .-spine_fill
