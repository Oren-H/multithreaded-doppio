# @function defeq_two_types
.text
.globl defeq_two_types
.type defeq_two_types, @function
defeq_two_types:
    cmpb $6, 0(%r11,%r10,8)
    je defeq_lazy__pz2_c
    cmpb $4, 0(%r11,%r10,8)
    jne defeq_lazy__q2h
    movl 8(%r15,%rcx,4), %eax
    movl 16(%r15,%rax,4), %eax
    cmpb $4, 0(%r11,%rax,8)
    jne defeq_lazy__q2h
    jmp defeq_lazy__stuck
.size defeq_two_types, .-defeq_two_types
