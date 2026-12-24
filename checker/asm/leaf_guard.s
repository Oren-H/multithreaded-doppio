# @function leaf_guard leaf_go leaf_mark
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
    addl $1, 532(%r14)
    jb leaf_guard__wrap1
leaf_guard__run1:
    movq 928(%r14), %r10
    movl 532(%r14), %r11d
    movabsq $11400714819323198485, %r9
    xorl %esi, %esi
    xorl %edx, %edx
    xorl %edi, %edi
    movl %ebx, %r8d
leaf_guard__put:
    testl $256, 0(%r15,%r8,4)
    je leaf_guard__second
    movq %r9, %rcx
    imulq %r8, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %r8, 12582912(%r10,%rcx)
    jne leaf_guard__new
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_guard__second
leaf_guard__new:
    movq %r8, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    movl %r8d, (%rsp,%rdx,4)
    addq $1, %rdx
    cmpq $16, %rdx
    jae leaf_guard__walk1
leaf_guard__second:
    movl %edi, %r8d
    xorl %edi, %edi
    testl %r8d, %r8d
    jne leaf_guard__put
leaf_guard__look:
    cmpq %rdx, %rsi
    jae leaf_guard__walk1
    movl (%rsp,%rsi,4), %ecx
    addq $1, %rsi
    movzbl 0(%r15,%rcx,4), %eax
    cmpl $5, %eax
    jb leaf_guard__fvar
    cmpl $7, %eax
    ja leaf_guard__more
    movl 8(%r15,%rcx,4), %r8d
    movl 4(%r15,%rcx,4), %edi
    jmp leaf_guard__put
leaf_guard__more:
    cmpl $8, %eax
    jne leaf_guard__fvar
    movl 24(%r15,%rcx,4), %edi
leaf_guard__fvar:
    movl 12(%r15,%rcx,4), %r8d
    jmp leaf_guard__put
leaf_guard__walk1:
    movl %ebp, %edi
    movq %rsp, %rbp
    callq leaf_go
    movl $1, %eax
    cmpq $0, 4096(%rsp)
    je leaf_guard__out
    addl $1, 532(%r14)
    jb leaf_guard__wrap2
leaf_guard__run2:
    movq 928(%r14), %r10
    movl 532(%r14), %r11d
    movq 4096(%rsp), %r8
    movl %ebx, %edi
    movq %rsp, %rbp
    callq leaf_mark
    xorl %eax, %eax
    testq %r8, %r8
    sete %al
leaf_guard__out:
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
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_go__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %rdi, 12582912(%r10,%rcx)
    jne leaf_go__enter
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_go__ret
leaf_go__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdi, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, %al
    je leaf_go__two
    cmpb $2, %al
    je leaf_go__fvar
    cmpb $6, %al
    je leaf_go__two
    cmpb $7, %al
    je leaf_go__two
    cmpb $8, %al
    je leaf_go__let
    cmpb $11, %al
    je leaf_go__proj
    jmp leaf_go__out
leaf_go__two:
    movl 4(%r15,%rbx,4), %edi
    callq leaf_go
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go
leaf_go__let:
    movl 8(%r15,%rbx,4), %edi
    callq leaf_go
    movl 12(%r15,%rbx,4), %edi
    callq leaf_go
    movl 24(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go
leaf_go__proj:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go
leaf_go__fvar:
    movq 4096(%rbp), %r8
    xorl %ecx, %ecx
    cmpq %r8, %rcx
    je leaf_go__append
leaf_go__scan0:
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_go__type
    addq $1, %rcx
    cmpq %r8, %rcx
    jne leaf_go__scan0
leaf_go__append:
    cmpq $1024, %r8
    je cl_exhausted
    movl %ebx, (%rbp,%r8,4)
    addq $1, %r8
    movq %r8, 4096(%rbp)
leaf_go__type:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_go
leaf_go__out:
    popq %rbx
leaf_go__ret:
    retq
.size leaf_go, .-leaf_go
.globl leaf_mark
.type leaf_mark, @function
leaf_mark:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_mark__ret
    movabsq $11400714819323198485, %rcx
    imulq %rdi, %rcx
    shrq $44, %rcx
    andq $-16, %rcx
    cmpq %rdi, 12582912(%r10,%rcx)
    jne leaf_mark__enter
    cmpl %r11d, 12582920(%r10,%rcx)
    je leaf_mark__ret
leaf_mark__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdi, 12582912(%r10,%rcx)
    movl %r11d, 12582920(%r10,%rcx)
    pushq %rbx
    movq %rdi, %rbx
    cmpb $5, %al
    je leaf_mark__two
    cmpb $2, %al
    je leaf_mark__fvar
    cmpb $6, %al
    je leaf_mark__two
    cmpb $7, %al
    je leaf_mark__two
    cmpb $8, %al
    je leaf_mark__let
    cmpb $11, %al
    je leaf_mark__type
    jmp leaf_mark__out
leaf_mark__two:
    movl 4(%r15,%rbx,4), %edi
    callq leaf_mark
    testq %r8, %r8
    je leaf_mark__out
    movl 8(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark
leaf_mark__let:
    movl 8(%r15,%rbx,4), %edi
    callq leaf_mark
    testq %r8, %r8
    je leaf_mark__out
    movl 12(%r15,%rbx,4), %edi
    callq leaf_mark
    testq %r8, %r8
    je leaf_mark__out
    movl 24(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark
leaf_mark__fvar:
    xorl %ecx, %ecx
leaf_mark__scan:
    cmpl %ebx, (%rbp,%rcx,4)
    je leaf_mark__hit
    addq $1, %rcx
    cmpq %r8, %rcx
    jne leaf_mark__scan
    jmp leaf_mark__type
leaf_mark__hit:
    subq $1, %r8
    je leaf_mark__out
    movl (%rbp,%r8,4), %edx
    movl %edx, (%rbp,%rcx,4)
leaf_mark__type:
    movl 12(%r15,%rbx,4), %edi
    popq %rbx
    jmp leaf_mark
leaf_mark__out:
    popq %rbx
leaf_mark__ret:
    retq
.size leaf_mark, .-leaf_mark
