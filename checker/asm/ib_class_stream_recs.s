# @function ib_class_stream_recs

.text
.globl ib_class_stream_recs
.type ib_class_stream_recs, @function
ib_class_stream_recs:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq 64(%rdi), %rbx
    movl 8(%rdi), %ebp
ib_class_stream_recs__loop:
    testq %rbp, %rbp
    je ib_class_stream_recs__done
    movl 0(%rbx), %edi
    movq 24(%rbx), %rsi
    movl 4(%rbx), %edx
    xorl %ecx, %ecx
    callq check_constant_val
    addq $48, %rbx
    subq $1, %rbp
    jmp ib_class_stream_recs__loop
ib_class_stream_recs__done:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size ib_class_stream_recs, .-ib_class_stream_recs
