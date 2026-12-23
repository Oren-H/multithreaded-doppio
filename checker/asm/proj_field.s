# @function proj_field proj_field_of proj_field_def
.text
.globl proj_field
.type proj_field, @function
proj_field:
    xorl %r8d, %r8d
    cmpb $6, 0(%r15,%rcx,4)
    jne proj_field__value
proj_field__peel:
    movl 8(%r15,%rcx,4), %ecx
    addq $1, %r8
    cmpb $6, 0(%r15,%rcx,4)
    je proj_field__peel
proj_field__value:
    cmpb $11, 0(%r15,%rcx,4)
    jne proj_field__other
    movl 12(%r15,%rcx,4), %eax
    cmpb $1, 0(%r15,%rax,4)
    jne proj_field__other
    cmpq $0, 8(%r15,%rax,4)
    jne proj_field__other
    movl %edi, %eax
    movl %esi, %r9d
    xorl %r10d, %r10d
    cmpb $5, 0(%r15,%rax,4)
    jne proj_field__heads
proj_field__count:
    cmpb $5, 0(%r15,%r9,4)
    jne proj_field__other
    movl 4(%r15,%rax,4), %eax
    movl 4(%r15,%r9,4), %r9d
    addq $1, %r10
    cmpb $5, 0(%r15,%rax,4)
    je proj_field__count
proj_field__heads:
    cmpl %r9d, %eax
    jne proj_field__other
    subq %r8, %r10
    jbe proj_field__other
    cmpq $16, %r10
    ja proj_field__other
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $184, %rsp
    movq %r10, 128(%rsp)
    movq %rcx, 136(%rsp)
    movq %rdx, %r12
    movl %edi, %ebx
    movl %esi, %ebp
    xorl %r13d, %r13d
proj_field__args:
    movl 8(%r15,%rbx,4), %eax
    movl 8(%r15,%rbp,4), %edx
    cmpl %edx, %eax
    je proj_field__arg_eq
    addq $1, %r13
proj_field__arg_eq:
    movl %eax, -8(%rsp,%r10,8)
    movl %edx, -4(%rsp,%r10,8)
    movl 4(%r15,%rbx,4), %ebx
    movl 4(%r15,%rbp,4), %ebp
    subq $1, %r10
    jne proj_field__args
    movq %r13, 144(%rsp)
    movl 8(%r15,%rbx,4), %ebx
    movl 8(%r15,%rbp,4), %ebp
    cmpl %ebp, %ebx
    jne proj_field__f
    testq %r13, %r13
    je proj_field__old
proj_field__f:
    movl %ebp, %edi
    callq proj_field_def
    testl %eax, %eax
    je proj_field__old
    movl %ebx, %edi
    movq 136(%rsp), %rsi
    movq %r12, %rdx
    callq proj_field_of
    movl %eax, %r13d
    cmpl $1, %eax
    je proj_field__old
    cmpl %ebp, %ebx
    je proj_field__one
    testl %eax, %eax
    je proj_field__old
    movl %ebp, %edi
    movq 136(%rsp), %rsi
    movq %r12, %rdx
    callq proj_field_of
    cmpl $1, %eax
    jbe proj_field__old
    movl %eax, %ebx
    jmp proj_field__two
proj_field__one:
    cmpq $0, 144(%rsp)
    je proj_field__yes
    movl %r13d, %ebx
    testl %r13d, %r13d
    je proj_field__stuck
proj_field__two:
    xorl %ebp, %ebp
proj_field__make:
    movl %r13d, %edi
    movl (%rsp,%rbp,8), %esi
    callq st_mk_app
    movl %eax, %r13d
    movl %ebx, %edi
    movl 4(%rsp,%rbp,8), %esi
    callq st_mk_app
    movl %eax, %ebx
    addq $1, %rbp
    cmpq 128(%rsp), %rbp
    jb proj_field__make
    movl %r13d, %edi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    movl %eax, %r13d
    movl %ebx, %edi
    xorl %esi, %esi
    movq %r12, %rdx
    callq whnf_core
    cmpl %eax, %r13d
    je proj_field__yes
    movl %r13d, %edi
    movl %eax, %esi
    movq %r12, %rdx
    callq defeq
    jmp proj_field__ret
proj_field__stuck:
    xorl %ebp, %ebp
proj_field__ask:
    movl (%rsp,%rbp,8), %edi
    movl 4(%rsp,%rbp,8), %esi
    cmpl %esi, %edi
    je proj_field__ask_n
    movq %r12, %rdx
    callq defeq
    testl %eax, %eax
    je proj_field__old
proj_field__ask_n:
    addq $1, %rbp
    cmpq 128(%rsp), %rbp
    jb proj_field__ask
proj_field__yes:
    movl $1, %eax
    jmp proj_field__ret
proj_field__old:
    movl $2, %eax
proj_field__ret:
    addq $184, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
proj_field__other:
    movl $2, %eax
    retq
.size proj_field, .-proj_field
.globl proj_field_of
.type proj_field_of, @function
proj_field_of:
    movl %edi, %eax
    cmpb $5, 0(%r15,%rax,4)
    jne proj_field_of__head
proj_field_of__walk:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je proj_field_of__walk
proj_field_of__head:
    cmpb $4, 0(%r15,%rax,4)
    jne proj_field_of__old
    movl 8(%r15,%rax,4), %eax
    movl 16(%r15,%rax,4), %eax
    testl %eax, %eax
    je proj_field_of__old
    movq 1248(%r14), %r8
    cmpb $2, (%r8,%rax,8)
    jne proj_field_of__old
    pushq %rbx
    subq $16, %rsp
    movq %rdx, 0(%rsp)
    movl %edi, %edx
    movl 8(%r15,%rsi,4), %edi
    movq 24(%r15,%rsi,4), %rsi
    callq st_mk_proj
    movl %eax, %ebx
    movl %eax, %edi
    xorl %esi, %esi
    movq 0(%rsp), %rdx
    callq whnf_core
    cmpl %eax, %ebx
    jne proj_field_of__ret
    xorl %eax, %eax
proj_field_of__ret:
    addq $16, %rsp
    popq %rbx
    retq
proj_field_of__old:
    movl $1, %eax
    retq
.size proj_field_of, .-proj_field_of
.globl proj_field_def
.type proj_field_def, @function
proj_field_def:
    movl %edi, %eax
    cmpb $5, 0(%r15,%rax,4)
    jne proj_field_def__head
proj_field_def__walk:
    movl 4(%r15,%rax,4), %eax
    cmpb $5, 0(%r15,%rax,4)
    je proj_field_def__walk
proj_field_def__head:
    cmpb $4, 0(%r15,%rax,4)
    jne proj_field_def__no
    movl 8(%r15,%rax,4), %eax
    movl 16(%r15,%rax,4), %eax
    testl %eax, %eax
    je proj_field_def__no
    movq 1248(%r14), %r11
    cmpb $2, (%r11,%rax,8)
    jne proj_field_def__no
    movl $1, %eax
    retq
proj_field_def__no:
    xorl %eax, %eax
    retq
.size proj_field_def, .-proj_field_def
