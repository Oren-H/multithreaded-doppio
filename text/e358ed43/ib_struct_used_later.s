# @function ib_struct_used_later

.text
.globl ib_struct_used_later
.type ib_struct_used_later, @function
ib_struct_used_later:
    subq $8, %rsp
    movl %esi, %esi
    movl %edx, %edx
    leaq 1(%rsi,%rdx), %rax
    movl %edi, %esi
    movq %rax, %rdi
    callq ib_strip_pis_body
    addq $8, %rsp
    testl %eax, %eax
    je ib_struct_used_later__no
    movl %eax, %esi
    xorl %edi, %edi
    jmp has_loose_bvar
ib_struct_used_later__no:
    xorl %eax, %eax
    retq
.size ib_struct_used_later, .-ib_struct_used_later
