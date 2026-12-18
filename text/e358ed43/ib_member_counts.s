# @function ib_member_counts

.text
.globl ib_member_counts
.type ib_member_counts, @function
ib_member_counts:
    movq 48(%rdi), %r8
    movl 0(%rdi), %r9d
    xorl %r10d, %r10d
    movq 40(%rdi), %rax
    movq (%rax), %rax
    shrq $16, %rax
    movzwl %ax, %r11d
    addq %r9, %r11
ib_member_counts__loop:
    cmpq %r9, %r10
    jae ib_member_counts__done
    movl 4(%r8), %eax
    xorl %ecx, %ecx
ib_member_counts__pis:
    cmpb $7, 0(%r15,%rax,4)
    jne ib_member_counts__pis_end
    movl 8(%r15,%rax,4), %eax
    addq $1, %rcx
    jmp ib_member_counts__pis
ib_member_counts__pis_end:
    cmpb $3, 0(%r15,%rax,4)
    jne ib_member_counts__byrec
    movl 12(%rdi), %edx
    subq %rdx, %rcx
    jb cl_reject
    movl %ecx, 12(%r8)
    jmp ib_member_counts__next
ib_member_counts__byrec:
    movq 64(%rdi), %rsi
    movl 8(%rdi), %edx
ib_member_counts__find:
    testq %rdx, %rdx
    je cl_reject
    cmpl %r10d, 16(%rsi)
    je ib_member_counts__found
    addq $48, %rsi
    subq $1, %rdx
    jmp ib_member_counts__find
ib_member_counts__found:
    movl 12(%rsi), %ecx
    movl 8(%rsi), %eax
    cmpq %r11, %rcx
    jb cl_reject
    cmpq %rcx, %rax
    jb cl_reject
    subq %rcx, %rax
    movq %rcx, %rdx
    subq %r11, %rdx
    movl 12(%rdi), %esi
    cmpq %rsi, %rdx
    je ib_member_counts__set
    movl 8(%rdi), %edx
    cmpq %rdx, %r9
    jae cl_reject
    addq %rdx, %rsi
    addq %r11, %rsi
    subq %r9, %rsi
    cmpq %rcx, %rsi
    ja cl_reject
ib_member_counts__set:
    movl %eax, 12(%r8)
ib_member_counts__next:
    addq $40, %r8
    addq $1, %r10
    jmp ib_member_counts__loop
ib_member_counts__done:
    retq
.size ib_member_counts, .-ib_member_counts
