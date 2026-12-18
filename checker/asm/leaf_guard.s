# @function leaf_guard leaf_go

.text
.globl leaf_guard
.type leaf_guard, @function
leaf_guard:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    testl $256, 0(%r15,%rdi,4)
    jne leaf_guard__walk
    movl $1, %eax
    retq
leaf_guard__walk:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsp, %rax
    subq 56(%r14), %rax
    jb cl_exhausted
leaf_guard__room:
    cmpq $4128, %rax
    jb cl_exhausted
    subq $4128, %rsp
    movl %edi, %ebp
    movl %esi, %ebx
    movq $0, 4096(%rsp)
    movq $0, 4104(%rsp)
    movq $0, 4112(%rsp)
    addl $1, 532(%r14)
    jb leaf_guard__wrap1
leaf_guard__run1:
    movl %ebp, %edi
    movq %rsp, %rsi
    callq leaf_go
    movq $1, 4104(%rsp)
    addl $1, 532(%r14)
    jb leaf_guard__wrap2
leaf_guard__run2:
    movl %ebx, %edi
    movq %rsp, %rsi
    callq leaf_go
    xorl %eax, %eax
    movq 4112(%rsp), %rcx
    cmpq 4096(%rsp), %rcx
    sete %al
    addq $4128, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
leaf_guard__wrap1:
    callq walk_wrap
    jmp leaf_guard__run1
leaf_guard__wrap2:
    callq walk_wrap
    jmp leaf_guard__run2
.size leaf_guard, .-leaf_guard
.globl leaf_go
.type leaf_go, @function
leaf_go:
    movl %edi, %edi
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_go__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    addq 928(%r14), %rcx
    addq $12582912, %rcx
    movl 532(%r14), %edx
    cmpq %rdi, 0(%rcx)
    jne leaf_go__enter
    cmpl %edx, 8(%rcx)
    je leaf_go__ret
leaf_go__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdi, 0(%rcx)
    movl %edx, 8(%rcx)
    movl $1, 12(%rcx)
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rdi, %rbx
    movq %rsi, %rbp
    cmpb $5, %al
    je leaf_go__two
    cmpb $6, %al
    je leaf_go__two
    cmpb $7, %al
    je leaf_go__two
    cmpb $2, %al
    je leaf_go__fvar
    cmpb $8, %al
    je leaf_go__let
    cmpb $11, %al
    je leaf_go__proj
    jmp leaf_go__out
leaf_go__two:
    movl 4(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 8(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    popq %r12
    popq %rbp
    popq %rbx
    jmp leaf_go
leaf_go__let:
    movl 8(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 12(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
    movl 24(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
    jmp leaf_go__out
leaf_go__proj:
    movl 12(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
    jmp leaf_go__out
leaf_go__fvar:
    movq 4096(%rbp), %r8
    cmpq $0, 4104(%rbp)
    jne leaf_go__mark
    xorl %ecx, %ecx
leaf_go__scan0:
    cmpq %r8, %rcx
    je leaf_go__append
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go__type
    addq $1, %rcx
    jmp leaf_go__scan0
leaf_go__append:
    cmpq $1024, %r8
    je cl_exhausted
    movl %ebx, (%rbp,%r8,4)
    addq $1, %r8
    movq %r8, 4096(%rbp)
    jmp leaf_go__type
leaf_go__mark:
    movq 4112(%rbp), %rcx
    movq %rcx, %r9
leaf_go__scan1:
    cmpq %r8, %rcx
    je leaf_go__type
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go__hit
    addq $1, %rcx
    jmp leaf_go__scan1
leaf_go__hit:
    movl (%rbp,%r9,4), %edx
    movl %edx, (%rbp,%rcx,4)
    movl %ebx, (%rbp,%r9,4)
    addq $1, %r9
    movq %r9, 4112(%rbp)
leaf_go__type:
    movl 12(%r15,%rbx,4), %edi
    movq %rbp, %rsi
    callq leaf_go
leaf_go__out:
    popq %r12
    popq %rbp
    popq %rbx
leaf_go__ret:
    retq
.size leaf_go, .-leaf_go
