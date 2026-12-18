# @function ib_rec_k_expected ib_block_nested_bit

.text
.globl ib_rec_k_expected
.type ib_rec_k_expected, @function
ib_rec_k_expected:
    cmpl $4294967295, 16(%rsi)
    je ib_rec_k_expected__no
    cmpl $1, 56(%rsi)
    jne ib_rec_k_expected__no
    movq 32(%rsi), %rax
    cmpl $0, 8(%rax)
    jne ib_rec_k_expected__no
    subq $8, %rsp
    xorl %esi, %esi
    callq ib_flags_at
    addq $8, %rsp
    andl $1024, %eax
    je ib_rec_k_expected__no
    movl $1, %eax
    retq
ib_rec_k_expected__no:
    xorl %eax, %eax
    retq
.size ib_rec_k_expected, .-ib_rec_k_expected
.globl ib_block_nested_bit
.type ib_block_nested_bit, @function
ib_block_nested_bit:
    movl $1, %eax
    testl %esi, %esi
    je ib_block_nested_bit__ret
    movl 0(%rdi), %r8d
    movl 8(%rdi), %edx
    movq 64(%rdi), %rcx
ib_block_nested_bit__loop:
    testq %rdx, %rdx
    je ib_block_nested_bit__no
    cmpl %r8d, 16(%rcx)
    jae ib_block_nested_bit__ret
    addq $48, %rcx
    subq $1, %rdx
    jmp ib_block_nested_bit__loop
ib_block_nested_bit__no:
    xorl %eax, %eax
ib_block_nested_bit__ret:
    retq
.size ib_block_nested_bit, .-ib_block_nested_bit
