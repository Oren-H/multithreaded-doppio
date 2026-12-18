# @function ib_check_bound

.text
.globl ib_check_bound
.type ib_check_bound, @function
ib_check_bound:
    pushq %rbx
    movq %rdi, %rbx
    xorl %esi, %esi
    callq ib_flags_at
    movq %rbx, %rdi
    popq %rbx
    testl $2, %edx
    je ib_check_bound__none
    xorl %esi, %esi
    jmp ib_check_ctors
ib_check_bound__none:
    retq
.size ib_check_bound, .-ib_check_bound
