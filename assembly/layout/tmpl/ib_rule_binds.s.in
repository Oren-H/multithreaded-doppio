# @function ib_rule_binds

.text
.globl ib_rule_binds
.type ib_rule_binds, @function
ib_rule_binds:
    subq $8, %rsp
    addq %rsi, %rdi
    movl %edx, %esi
    callq ib_strip_lams_body
    addq $8, %rsp
    testl %eax, %eax
    je cl_reject
    retq
.size ib_rule_binds, .-ib_rule_binds
