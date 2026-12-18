# @function ib_iota_parts_rel ib_list_lvl_eq ib_list_ann_eq

.text
.globl ib_iota_parts_rel
.type ib_iota_parts_rel, @function
ib_iota_parts_rel:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdx, %rbx
    movq %rcx, %rbp
    movq %rdi, %r12
    movq %rsi, %r13
    movq %r8, 0(%rsp)
    movq 16(%rbx), %rdi
    movq 24(%rbx), %rsi
    movq 16(%rbp), %rdx
    movq 24(%rbp), %rcx
    callq lps_eq
    testl %eax, %eax
    je ib_iota_parts_rel__no
    movl 32(%rbx), %eax
    cmpl 32(%rbp), %eax
    jne ib_iota_parts_rel__no
    movq 40(%rbx), %rdi
    movq 48(%rbx), %rsi
    movq 40(%rbp), %rdx
    movq 48(%rbp), %rcx
    callq lps_eq
    testl %eax, %eax
    je ib_iota_parts_rel__no
    movq 0(%rbx), %rdi
    movq 8(%rbx), %rsi
    movq 0(%rbp), %rdx
    movq 8(%rbp), %rcx
    callq ib_list_lvl_eq
    testl %eax, %eax
    jne ib_iota_parts_rel__yes
    cmpl $0, 12(%r13)
    jne ib_iota_parts_rel__no
    movq 0(%rsp), %rdi
    movl 16(%r12), %esi
    callq ib_strip_pis
    testq %rax, %rax
    je ib_iota_parts_rel__no
    movq %rdx, %rdi
    movq 0(%rsp), %rsi
    movq 56(%rbp), %rdx
    movq 64(%rbp), %rcx
    callq ib_list_ann_eq
    testl %eax, %eax
    je ib_iota_parts_rel__no
    movq 0(%rbx), %rdi
    movq 8(%rbx), %rsi
    movq 0(%rbp), %rdx
    movq 8(%rbp), %rcx
    callq ib_list_ann_eq
    jmp ib_iota_parts_rel__ret
ib_iota_parts_rel__yes:
    movl $1, %eax
    jmp ib_iota_parts_rel__ret
ib_iota_parts_rel__no:
    xorl %eax, %eax
ib_iota_parts_rel__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_iota_parts_rel, .-ib_iota_parts_rel

.globl ib_list_lvl_eq
.type ib_list_lvl_eq, @function
ib_list_lvl_eq:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rdx, %rbp
    movq $0, 0(%rsp)
    cmpq %rcx, %rsi
    jne ib_list_lvl_eq__min
    movq $1, 0(%rsp)
ib_list_lvl_eq__min:
    movq %rsi, %r12
    cmpq %rcx, %r12
    jbe ib_list_lvl_eq__go
    movq %rcx, %r12
ib_list_lvl_eq__go:
    xorl %r13d, %r13d
ib_list_lvl_eq__loop:
    cmpq %r12, %r13
    jae ib_list_lvl_eq__end
    movl (%rbx,%r13,4), %edi
    movl (%rbp,%r13,4), %esi
    callq ib_lvl_eq
    testl %eax, %eax
    je ib_list_lvl_eq__ret
    addq $1, %r13
    jmp ib_list_lvl_eq__loop
ib_list_lvl_eq__end:
    movq 0(%rsp), %rax
ib_list_lvl_eq__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_list_lvl_eq, .-ib_list_lvl_eq

.globl ib_list_ann_eq
.type ib_list_ann_eq, @function
ib_list_ann_eq:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rdx, %rbp
    movq $0, 0(%rsp)
    cmpq %rcx, %rsi
    jne ib_list_ann_eq__min
    movq $1, 0(%rsp)
ib_list_ann_eq__min:
    movq %rsi, %r12
    cmpq %rcx, %r12
    jbe ib_list_ann_eq__go
    movq %rcx, %r12
ib_list_ann_eq__go:
    xorl %r13d, %r13d
ib_list_ann_eq__loop:
    cmpq %r12, %r13
    jae ib_list_ann_eq__end
    movl (%rbx,%r13,4), %edi
    movl (%rbp,%r13,4), %esi
    callq ib_ann_eq
    testl %eax, %eax
    je ib_list_ann_eq__ret
    addq $1, %r13
    jmp ib_list_ann_eq__loop
ib_list_ann_eq__end:
    movq 0(%rsp), %rax
ib_list_ann_eq__ret:
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_list_ann_eq, .-ib_list_ann_eq
