# @function ib_stream_closed

.text
.globl ib_stream_closed
.type ib_stream_closed, @function
ib_stream_closed:
    movzwl 2(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne ib_stream_closed__range
ib_stream_closed__fv:
    testl $256, (%r15,%rdi,4)
    jne ib_stream_closed__no
    testl $256, (%r15,%rsi,4)
    jne ib_stream_closed__no
    movl $1, %eax
    retq
ib_stream_closed__range:
    cmpl $65535, %eax
    jne ib_stream_closed__no
    pushq %rdi
    pushq %rsi
    subq $8, %rsp
    movq %rdi, %rdx
    xorl %edi, %edi
    movl $4294967295, %esi
    callq has_loose_bvar_in
    addq $8, %rsp
    popq %rsi
    popq %rdi
    testl %eax, %eax
    je ib_stream_closed__fv
ib_stream_closed__no:
    xorl %eax, %eax
    retq
.size ib_stream_closed, .-ib_stream_closed
