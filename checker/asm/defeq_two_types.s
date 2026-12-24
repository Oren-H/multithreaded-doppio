# @function defeq_two_types
.text
.globl defeq_two_types
.type defeq_two_types, @function
defeq_two_types:
    cmpb $6, 0(%r11,%r10,8)
    je defeq_lazy__pz2_c
    cmpb $4, 0(%r11,%r10,8)
    jne defeq_lazy__q2h
    movl 8(%r15,%rcx,4), %eax
    movl 16(%r15,%rax,4), %eax
    cmpb $4, 0(%r11,%rax,8)
    jne defeq_lazy__q2h
    cmpl %edx, %ecx
    jne defeq_lazy__stuck
    movl %ebx, 16(%rsp)
    movl %ebx, %edi
    movl (%rsp), %esi
    movq %rsp, %rbx
defeq_two_types__walk:
    movl 8(%r15,%rdi,4), %eax
    movl 8(%r15,%rsi,4), %edx
    cmpl %edx, %eax
    jne defeq_two_types__put
defeq_two_types__down:
    movl 4(%r15,%rdi,4), %edi
    movl 4(%r15,%rsi,4), %esi
    cmpb $5, (%r15,%rdi,4)
    jne defeq_two_types__end
    cmpb $5, (%r15,%rsi,4)
    je defeq_two_types__walk
defeq_two_types__end:
    cmpl %esi, %edi
    jne defeq_two_types__no
    movq %rsp, 24(%rbx)
    andq $-16, %rsp
defeq_two_types__loop:
    movq 24(%rbx), %rcx
    cmpq %rbx, %rcx
    je defeq_two_types__yes
    movl (%rcx), %edi
    movl 4(%rcx), %esi
    addq $8, %rcx
    movq %rcx, 24(%rbx)
    movq 8(%rbx), %rdx
    callq defeq
    testl %eax, %eax
    jne defeq_two_types__loop
defeq_two_types__no:
    movq %rbx, %rsp
    movl 16(%rsp), %edi
    movl (%rsp), %esi
    movq 8(%rsp), %rdx
    addq $32, %rsp
    popq %rbx
    jmp stuck_irrel
defeq_two_types__put:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    shlq $32, %rdx
    orq %rax, %rdx
    pushq %rdx
    jmp defeq_two_types__down
defeq_two_types__yes:
    movq %rbx, %rsp
    jmp defeq_lazy__true
.size defeq_two_types, .-defeq_two_types
