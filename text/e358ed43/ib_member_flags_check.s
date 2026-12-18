# @function ib_member_flags_check

.text
.globl ib_member_flags_check
.type ib_member_flags_check, @function
ib_member_flags_check:
    movq 48(%rdi), %r8
    movq 56(%rdi), %r9
    movl 0(%rdi), %ecx
    movl 24(%rdi), %r10d
    xorl %edx, %edx
    testq %rcx, %rcx
    je ib_member_flags_check__done
ib_member_flags_check__loop:
    movl 32(%r8), %eax
    testl $1024, %eax
    je ib_member_flags_check__proj
    testq %rdx, %rdx
    jne cl_reject
    cmpl $1, 0(%rdi)
    jne cl_reject
    testl $2, %r10d
    je cl_reject
    cmpl $1, 20(%r8)
    jne cl_reject
    movl 16(%r8), %r11d
    imulq $24, %r11, %r11
    cmpl $0, 8(%r9,%r11)
    jne cl_reject
ib_member_flags_check__proj:
    testl $2048, %eax
    je ib_member_flags_check__eta
    cmpl $1, 20(%r8)
    jne cl_reject
    cmpl $0, 12(%r8)
    jne cl_reject
    testl $512, %eax
    jne cl_reject
ib_member_flags_check__eta:
    testl $4096, %eax
    je ib_member_flags_check__next
    testl $2048, %eax
    je cl_reject
    testl %esi, %esi
    jne cl_reject
ib_member_flags_check__next:
    addq $40, %r8
    incq %rdx
    decq %rcx
    jne ib_member_flags_check__loop
ib_member_flags_check__done:
    retq
.size ib_member_flags_check, .-ib_member_flags_check
