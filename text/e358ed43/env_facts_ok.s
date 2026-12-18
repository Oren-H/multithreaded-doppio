# @function env_facts_ok

.text
.globl env_facts_ok
.type env_facts_ok, @function
env_facts_ok:
    movl 8204(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    setne %al
    movl 8208(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    setne %dl
    cmpb %dl, %al
    jne env_facts_ok__fail
    movl 8212(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    setne %dl
    cmpb %dl, %al
    jne env_facts_ok__fail
    movl 8320(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    jne env_facts_ok__bool
    movl 8324(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_facts_ok__slice
env_facts_ok__bool:
    movl 8364(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_facts_ok__fail
    movl 8368(%r14), %ecx
    cmpl $0, 16(%r15,%rcx,4)
    je env_facts_ok__fail
env_facts_ok__slice:
    movq 1256(%r14), %r8
    movq 1248(%r14), %r9
    cmpq %r8, %rdi
    je env_facts_ok__ok
env_facts_ok__walk:
    movq 0(%rdi), %rax
    movzbl %al, %ecx
    cmpl $6, %ecx
    je env_facts_ok__rec
    cmpl $4, %ecx
    je env_facts_ok__ind
env_facts_ok__next:
    shrq $32, %rax
    leaq (%rdi,%rax,8), %rdi
    cmpq %r8, %rdi
    jne env_facts_ok__walk
env_facts_ok__ok:
    movl $1, %eax
    retq
env_facts_ok__fail:
    xorl %eax, %eax
    retq
env_facts_ok__rec:
    movl 32(%rdi), %ecx
    testl %ecx, %ecx
    je env_facts_ok__next
    movl 36(%rdi), %edx
    leaq (%r9,%rdx,8), %rdx
env_facts_ok__rule:
    movl 0(%rdx), %esi
    movl 16(%r15,%rsi,4), %esi
    testl %esi, %esi
    je env_facts_ok__fail
    cmpb $5, 0(%r9,%rsi,8)
    jne env_facts_ok__fail
    addq $16, %rdx
    subq $1, %rcx
    jne env_facts_ok__rule
    jmp env_facts_ok__next
env_facts_ok__ind:
    movl 40(%rdi), %edx
    testl %edx, %edx
    je env_facts_ok__next
    movl 0(%r9,%rdx,8), %esi
    cmpl $0, 16(%r15,%rsi,4)
    je env_facts_ok__fail
    jmp env_facts_ok__next
.size env_facts_ok, .-env_facts_ok
