# @function leaf_guard leaf_go leaf_mark
.text
.globl leaf_guard
.type leaf_guard, @function
leaf_guard:
    testb $1, 96(%r14)
    jne leaf_guard_b
leaf_guard__door:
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
    movl %edi, 4108(%rsp)
    movl %esi, 4112(%rsp)
    movq %r13, 4120(%rsp)
    addl $65536, 3640(%r14)
    jb leaf_guard__wrap1
leaf_guard__run1:
    movl 3908(%r14), %eax
    movl %eax, 4104(%rsp)
    movl $0, 3908(%r14)
    movl 3640(%r14), %r11d
    shlq $32, %r11
    movq 928(%r14), %r10
    xorl %esi, %esi
    xorl %edx, %edx
    xorl %edi, %edi
    movl %ebx, %r8d
leaf_guard__put:
    testl $256, 0(%r15,%r8,4)
    je leaf_guard__second
    leaq (%r11,%r8), %rax
    imulq $-1640531535, %rax, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rax, 278921216(%r14,%rcx,8)
    je leaf_guard__second
    ja leaf_guard__other
    movq %rax, 278921216(%r14,%rcx,8)
    movl $1, 278921224(%r14,%rcx,8)
leaf_guard__new:
    movq %rdx, %rcx
    shlq $4, %rcx
    movq %r8, 12582912(%r10,%rcx)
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
    movq %rsi, %rcx
    shlq $4, %rcx
    movl 12582912(%r10,%rcx), %ecx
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
    shlq $4, %rdx
    movq $0, 12582912(%r10,%rdx)
    movl %ebp, %edi
    movq %rsp, %rbp
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq leaf_go
    cmpq $0, 3920(%r14)
    je leaf_guard__full
    movl $1, %eax
    cmpq $0, 4096(%rsp)
    je leaf_guard__out
    addl $65536, 3640(%r14)
    jb leaf_guard__wrap2
leaf_guard__run2:
    movq 4096(%rsp), %r8
    movl %ebx, %edi
    movq %rsp, %rbp
    leaq -8(%rsp), %rax
    movq %rax, 3920(%r14)
    callq leaf_mark
    cmpq $0, 3920(%r14)
    je leaf_guard__full
    xorl %eax, %eax
    testq %r8, %r8
    sete %al
leaf_guard__out:
    movl 4104(%rsp), %ecx
    movl %ecx, 3908(%r14)
    addq $4128, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    retq
leaf_guard__other:
    movq %rdx, %rcx
    shlq $4, %rcx
leaf_guard__in:
    subq $16, %rcx
    jb leaf_guard__new
    cmpq %r8, 12582912(%r10,%rcx)
    jne leaf_guard__in
    jmp leaf_guard__second
leaf_guard__wrap1:
    callq bw_clear
    jmp leaf_guard__run1
leaf_guard__wrap2:
    callq bw_clear
    jmp leaf_guard__run2
leaf_guard__full:
    movl 4104(%rsp), %ecx
    movl %ecx, 3908(%r14)
    subq $1, 96(%r14)
    movl 4108(%rsp), %edi
    movl 4112(%rsp), %esi
    movq 4120(%rsp), %r13
    addq $4128, %rsp
    popq %r12
    popq %rbp
    popq %rbx
    jmp leaf_guard_b
    retq
.size leaf_guard, .-leaf_guard
.globl leaf_go
.type leaf_go, @function
leaf_go:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_go__ret
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je leaf_go__ret
    ja leaf_go__over
leaf_go__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdx, 278921216(%r14,%rcx,8)
    movl $1, 278921224(%r14,%rcx,8)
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
leaf_go__over:
    callq wk_look
    testl %eax, %eax
    jne leaf_go__ret
    movq 928(%r14), %r10
leaf_go__in:
    movq 12582912(%r10), %r9
    cmpq %rdi, %r9
    je leaf_go__ret
    addq $16, %r10
    testq %r9, %r9
    jne leaf_go__in
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp leaf_go__enter
.size leaf_go, .-leaf_go
.globl leaf_mark
.type leaf_mark, @function
leaf_mark:
    movl 0(%r15,%rdi,4), %eax
    testl $256, %eax
    je leaf_mark__ret
    movl 3640(%r14), %edx
    shlq $32, %rdx
    addq %rdi, %rdx
    imulq $-1640531535, %rdx, %rcx
    shrq $29, %rcx
    andl $262142, %ecx
    cmpq %rdx, 278921216(%r14,%rcx,8)
    je leaf_mark__ret
    ja leaf_mark__over
leaf_mark__enter:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movq %rdx, 278921216(%r14,%rcx,8)
    movl $1, 278921224(%r14,%rcx,8)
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
leaf_mark__over:
    pushq %r8
    callq wk_look
    popq %r8
    testl %eax, %eax
    jne leaf_mark__ret
    cmpl $-1, 3908(%r14)
    jae wk_own_full
    movl 0(%r15,%rdi,4), %eax
    jmp leaf_mark__enter
.size leaf_mark, .-leaf_mark
