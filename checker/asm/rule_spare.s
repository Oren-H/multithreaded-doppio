# @function rule_get_spare rule_put_more
.text
.globl rule_get_spare
.type rule_get_spare, @function
rule_get_spare:
    subq 904(%r14), %rdx
    andl $524272, %edx
    movl $16, %r8d
rule_get_spare__probe:
    movq 56098816(%r14,%rdx), %rcx
    testq %rcx, %rcx
    je rule_get_spare__miss
    cmpq %rax, %rcx
    jne rule_get_spare__next
    movq 56098824(%r14,%rdx), %rcx
    cmpl %esi, %ecx
    je rule_get_spare__found
rule_get_spare__next:
    leaq 16(%rdx), %rcx
    andl $240, %ecx
    andq $-256, %rdx
    orq %rcx, %rdx
    subl $1, %r8d
    jne rule_get_spare__probe
rule_get_spare__miss:
    xorl %eax, %eax
    retq
rule_get_spare__found:
    movq %rcx, %rax
    shrq $32, %rax
    retq
.size rule_get_spare, .-rule_get_spare
.globl rule_put_more
.type rule_put_more, @function
rule_put_more:
    movq (%r9,%rax), %rcx
    testq %rcx, %rcx
    je rule_put_more__here
    cmpq %rdx, %rcx
    jne rule_put_more__move
    cmpl %esi, 8(%r9,%rax)
    je rule_put_more__here
rule_put_more__move:
    movq 8(%r9,%rax), %rdi
    movq %rax, %r11
    andl $524272, %r11d
    movl $16, %r10d
rule_put_more__probe:
    cmpq $0, 56098816(%r14,%r11)
    je rule_put_more__free
    cmpq %rcx, 56098816(%r14,%r11)
    jne rule_put_more__next
    cmpl %edi, 56098824(%r14,%r11)
    je rule_put_more__here
rule_put_more__next:
    leaq 16(%r11), %rsi
    andl $240, %esi
    andq $-256, %r11
    orq %rsi, %r11
    subl $1, %r10d
    jne rule_put_more__probe
    movl $3, 3876(%r14)
    movl $0, 3892(%r14)
    jmp rule_put_more__here
rule_put_more__free:
    movq %rcx, 56098816(%r14,%r11)
    movq %rdi, 56098824(%r14,%r11)
rule_put_more__here:
    movq %rdx, (%r9,%rax)
    movq %r8, 8(%r9,%rax)
    retq
.size rule_put_more, .-rule_put_more
