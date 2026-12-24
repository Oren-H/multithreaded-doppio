# @function entry_layout_x cap_zero_rules cap_zero_again ovl_push_end ovl_pop_end
.text
.globl entry_layout_x
.type entry_layout_x, @function
entry_layout_x:
    subq $8, %rsp
    callq entry_layout
    addq $8, %rsp
    movabsq $6979325952, %rax
    cmpq $0, 2184(%r14)
    jne entry_layout_x__put
    movabsq $184952029184, %rax
entry_layout_x__put:
    addq %r14, %rax
    movq %rax, 3880(%r14)
    movl $1, 3876(%r14)
    retq
.size entry_layout_x, .-entry_layout_x
.globl cap_zero_rules
.type cap_zero_rules, @function
cap_zero_rules:
    subq $8, %rsp
    callq cap_zero_seen
    leaq 56098816(%r14), %rdi
    movl $524288, %esi
    callq cap_zero_seen
    addq $8, %rsp
    cmpl $1, 3876(%r14)
    jne kr_x2_clear
    retq
.size cap_zero_rules, .-cap_zero_rules
.globl cap_zero_again
.type cap_zero_again, @function
cap_zero_again:
    subq $8, %rsp
    callq cap_zero_seen
    leaq 56098816(%r14), %rdi
    movl $524288, %esi
    callq cap_zero_seen
    addq $8, %rsp
    movabsq $6979325952, %rdi
    addq %r14, %rdi
    movl $134217728, %esi
    jmp cap_zero_seen
.size cap_zero_again, .-cap_zero_again
.globl ovl_push_end
.type ovl_push_end, @function
ovl_push_end:
    addl $1, 3860(%r14)
    movl $0, 3856(%r14)
    retq
.size ovl_push_end, .-ovl_push_end
.globl ovl_pop_end
.type ovl_pop_end, @function
ovl_pop_end:
    addl $1, 3860(%r14)
    movl $0, 3856(%r14)
    testq %r9, %r9
    jne ovl_pop_end__ret
    movq 1392(%r14), %rax
    movq %rax, 544(%r14)
ovl_pop_end__ret:
    retq
.size ovl_pop_end, .-ovl_pop_end
