# @function dom_match dom_match_go

.text
.globl dom_match
.type dom_match, @function
dom_match:
    testq %rdx, %rdx
    je dom_match__k0
    cmpb $240, 1(%r15,%rdi,4)
    jae dom_match__tall
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rsi, %rbx
    movq %rdx, %rbp
    movl %ecx, %esi
    xorl %edx, %edx
    callq dom_match_go
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
dom_match__k0:
    xorl %eax, %eax
    cmpl %ecx, %edi
    sete %al
    retq
dom_match__tall:
    xorl %eax, %eax
    retq
.size dom_match, .-dom_match
.globl dom_match_go
.type dom_match_go, @function
dom_match_go:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movzwl 2(%r15,%rdi,4), %eax
    cmpq %rdx, %rax
    jbe dom_match_go__same
    movzbl 0(%r15,%rdi,4), %eax
    cmpb %al, 0(%r15,%rsi,4)
    jne dom_match_go__ntag
    cmpl $5, %eax
    jne dom_match_go__notapp
dom_match_go__app:
    movl 8(%r15,%rdi,4), %ecx
    movl 8(%r15,%rsi,4), %r8d
    movzwl 2(%r15,%rcx,4), %eax
    cmpq %rdx, %rax
    ja dom_match_go__app_open
    cmpl %r8d, %ecx
    jne dom_match_go__no
dom_match_go__app_f:
    movl 4(%r15,%rdi,4), %edi
    movl 4(%r15,%rsi,4), %esi
    jmp dom_match_go
dom_match_go__app_open:
    cmpb $1, 0(%r15,%rcx,4)
    jne dom_match_go__app_call
    movq 8(%r15,%rcx,4), %rax
    subq %rdx, %rax
    cmpq %rbp, %rax
    jae dom_match_go__no
    movq %rax, %r9
    negq %r9
    movl -4(%rbx,%r9,4), %r9d
    testq %rax, %rax
    je dom_match_go__app_w
    movzwl 2(%r15,%r9,4), %eax
    cmpq %rdx, %rax
    ja dom_match_go__no
dom_match_go__app_w:
    cmpl %r8d, %r9d
    jne dom_match_go__no
    jmp dom_match_go__app_f
dom_match_go__app_call:
    pushq %rdi
    pushq %rsi
    pushq %rdx
    movl %ecx, %edi
    movl %r8d, %esi
    callq dom_match_go
    popq %rdx
    popq %rsi
    popq %rdi
    testl %eax, %eax
    jne dom_match_go__app_f
    retq
dom_match_go__ntag:
    cmpl $1, %eax
    jne dom_match_go__no
dom_match_go__bvar:
    movq 8(%r15,%rdi,4), %rcx
    subq %rdx, %rcx
    cmpq %rbp, %rcx
    jae dom_match_go__no
    movq %rcx, %r8
    negq %r8
    movl -4(%rbx,%r8,4), %eax
    testq %rcx, %rcx
    je dom_match_go__w
    movzwl 2(%r15,%rax,4), %r8d
    cmpq %rdx, %r8
    ja dom_match_go__no
dom_match_go__w:
    cmpl %esi, %eax
    movl $0, %eax
    sete %al
    retq
dom_match_go__notapp:
    cmpl $1, %eax
    je dom_match_go__bvar
    cmpl $7, %eax
    je dom_match_go__bin
    cmpl $6, %eax
    je dom_match_go__bin
    cmpl $8, %eax
    je dom_match_go__let
    cmpl $11, %eax
    je dom_match_go__proj
dom_match_go__same:
    xorl %eax, %eax
    cmpl %esi, %edi
    sete %al
    retq
dom_match_go__no:
    xorl %eax, %eax
    retq
dom_match_go__bin:
    movl 4(%r15,%rdi,4), %ecx
    movl 4(%r15,%rsi,4), %r8d
    movzwl 2(%r15,%rcx,4), %eax
    cmpq %rdx, %rax
    ja dom_match_go__bin_open
    cmpl %r8d, %ecx
    jne dom_match_go__no
dom_match_go__bin_b:
    addq $1, %rdx
    cmpq $65535, %rdx
    jae dom_match_go__no
    movl 8(%r15,%rdi,4), %edi
    movl 8(%r15,%rsi,4), %esi
    jmp dom_match_go
dom_match_go__bin_open:
    cmpb $1, 0(%r15,%rcx,4)
    jne dom_match_go__bin_call
    movq 8(%r15,%rcx,4), %rax
    subq %rdx, %rax
    cmpq %rbp, %rax
    jae dom_match_go__no
    movq %rax, %r9
    negq %r9
    movl -4(%rbx,%r9,4), %r9d
    testq %rax, %rax
    je dom_match_go__bin_w
    movzwl 2(%r15,%r9,4), %eax
    cmpq %rdx, %rax
    ja dom_match_go__no
dom_match_go__bin_w:
    cmpl %r8d, %r9d
    jne dom_match_go__no
    jmp dom_match_go__bin_b
dom_match_go__bin_call:
    pushq %rdi
    pushq %rsi
    pushq %rdx
    movl %ecx, %edi
    movl %r8d, %esi
    callq dom_match_go
    popq %rdx
    popq %rsi
    popq %rdi
    testl %eax, %eax
    jne dom_match_go__bin_b
    retq
dom_match_go__let:
    pushq %rdi
    pushq %rsi
    pushq %rdx
    movl 8(%r15,%rdi,4), %edi
    movl 8(%r15,%rsi,4), %esi
    callq dom_match_go
    testl %eax, %eax
    je dom_match_go__drop
    movq 16(%rsp), %rdi
    movq 8(%rsp), %rsi
    movq 0(%rsp), %rdx
    movl 12(%r15,%rdi,4), %edi
    movl 12(%r15,%rsi,4), %esi
    callq dom_match_go
    popq %rdx
    popq %rsi
    popq %rdi
    testl %eax, %eax
    je dom_match_go__no
    addq $1, %rdx
    cmpq $65535, %rdx
    jae dom_match_go__no
    movl 24(%r15,%rdi,4), %edi
    movl 24(%r15,%rsi,4), %esi
    jmp dom_match_go
dom_match_go__drop:
    addq $24, %rsp
    retq
dom_match_go__proj:
    movl 8(%r15,%rdi,4), %eax
    cmpl %eax, 8(%r15,%rsi,4)
    jne dom_match_go__no
    movq 24(%r15,%rdi,4), %rax
    cmpq %rax, 24(%r15,%rsi,4)
    jne dom_match_go__no
    movl 12(%r15,%rdi,4), %edi
    movl 12(%r15,%rsi,4), %esi
    jmp dom_match_go
.size dom_match_go, .-dom_match_go
