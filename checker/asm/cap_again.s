# @function cl_leave cl_mark cl_again cap_restart cap_unresolve cap_zero_seen cap_tiers_2
.text
.globl cl_leave
.type cl_leave, @function
cl_leave:
    movl $3, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
.size cl_leave, .-cl_leave
.globl cl_mark
.type cl_mark, @function
cl_mark:
    xorl %ecx, %ecx
cl_mark__w:
    movq (%r14,%rcx), %rax
    movq %rax, 57737216(%r14,%rcx)
    addq $8, %rcx
    cmpq $4096, %rcx
    jne cl_mark__w
    movq 2184(%r14), %rax
    movq %rax, 57741312(%r14)
    jmp cap_tiers
.size cl_mark, .-cl_mark
.globl cl_again
.type cl_again, @function
cl_again:
    jmp cl_first
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
cl_again__go:
    callq cap_tiers_2
    callq drv_fold
cl_again__out:
    movl $0, %eax
    movq 8(%r14), %rbx
    movq 16(%r14), %rbp
    movq 24(%r14), %r12
    movq 32(%r14), %r13
    movq 48(%r14), %r15
    movq 0(%r14), %rsp
    movq 40(%r14), %r14
    retq
.size cl_again, .-cl_again
.globl cap_restart
.type cap_restart, @function
cap_restart:
    subq $8, %rsp
    xorl %ecx, %ecx
cap_restart__w:
    movq 57737216(%r14,%rcx), %rax
    movq %rax, (%r14,%rcx)
    addq $8, %rcx
    cmpq $4096, %rcx
    jne cap_restart__w
    leaq 2490368(%r14), %rdi
    movl $151552, %esi
    callq cap_zero_seen
    leaq 2785280(%r14), %rdi
    movl $65536, %esi
    callq cap_zero_seen
    leaq 2850816(%r14), %rdi
    movl $262144, %esi
    callq cap_zero_seen
    leaq 3145728(%r14), %rdi
    movl $262144, %esi
    callq cap_zero_seen
    leaq 4194304(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 20971520(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 37748736(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 54525952(%r14), %rdi
    movl $1572864, %esi
    callq cap_zero_seen
    leaq 56623104(%r14), %rdi
    movl $1081344, %esi
    callq cap_zero_again
    leaq 67108864(%r14), %rdi
    movl $201326592, %esi
    callq cap_zero_seen
    leaq 268435456(%r14), %rdi
    movl $8388608, %esi
    callq cap_zero_seen
    leaq 276824064(%r14), %rdi
    movl $58720256, %esi
    callq cap_zero_seen
    leaq 520093696(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 536870912(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 553648128(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    movq 920(%r14), %rdi
    movq 640(%r14), %rsi
    shrq $4, %rsi
    addq $1, %rsi
    shlq $4, %rsi
    callq cap_zero_seen
    leaq 587202560(%r14), %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    leaq 922746880(%r14), %rdi
    movl $134217728, %esi
    callq cap_zero_seen
    movabsq $2751463424, %rdi
    addq %r14, %rdi
    movl $134217728, %esi
    callq cap_zero_seen
    movabsq $2885681152, %rdi
    addq %r14, %rdi
    movl $268435456, %esi
    callq cap_zero_seen
    movabsq $3154116608, %rdi
    addq %r14, %rdi
    movl $67108864, %esi
    callq cap_zero_seen
    movabsq $7516192768, %rdi
    addq %r14, %rdi
    movl $33554432, %esi
    callq cap_zero_seen
    movabsq $7549747200, %rdi
    addq %r14, %rdi
    movl $16777216, %esi
    callq cap_zero_seen
    movabsq $7583301632, %rdi
    addq %r14, %rdi
    movl $268435456, %esi
    callq cap_zero_seen
    leaq 58265664(%r14), %rdi
    movl $262208, %esi
    callq cap_zero_seen
    movabsq $8589934592, %rdi
    addq %r14, %rdi
    movl $536870912, %esi
    callq cap_zero_seen
    movabsq $9126805504, %rdi
    addq %r14, %rdi
    movl $67108864, %esi
    callq cap_zero_seen
    movabsq $9193914368, %rdi
    addq %r14, %rdi
    movl $536870912, %esi
    callq cap_zero_seen
    movabsq $9730785280, %rdi
    addq %r14, %rdi
    movl $268435456, %esi
    callq cap_zero_seen
    movabsq $9999220736, %rdi
    addq %r14, %rdi
    movl $268435456, %esi
    callq cap_zero_seen
    movq 2144(%r14), %r15
    movq 72(%r14), %rax
    movq %rax, 2104(%r14)
    movq %rax, 2048(%r14)
    callq cap_unresolve
    callq cap_rehash
    movq 57739320(%r14), %rax
    movq %rax, 2104(%r14)
    movq 57739264(%r14), %rax
    movq %rax, 2048(%r14)
    addq $8, %rsp
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
    retq
.size cap_restart, .-cap_restart
.globl cap_unresolve
.type cap_unresolve, @function
cap_unresolve:
    movq 2104(%r14), %r8
    movl $2, %edi
    jmp cap_unresolve__test
cap_unresolve__node:
    movzbl (%r15,%rdi,4), %ecx
    testl %ecx, %ecx
    je cap_unresolve__pad
    cmpl $11, %ecx
    ja cap_unresolve__other
    movl %ecx, %edx
    subl $5, %edx
    cmpl $2, %edx
    jbe cap_unresolve__bin
    movq $0, 16(%r15,%rdi,4)
    movl $6, %esi
    movl $16, %eax
    cmpl $4, %ecx
    je cap_unresolve__const
    ja cap_unresolve__lit
    cmpl $2, %ecx
    jb cap_unresolve__bvar
    je cap_unresolve__fvar
    movl 8(%r15,%rdi,4), %edx
    movl (%r15,%rdx,4), %edx
    shrl $8, %edx
    andl $2, %edx
    orl %edx, %eax
    jmp cap_unresolve__put
cap_unresolve__bvar:
    movq 8(%r15,%rdi,4), %rdx
    cmpq $65536, %rdx
    jae cap_unresolve__put
    movq 384(%r14), %rcx
    movl %edi, (%rcx,%rdx,4)
    jmp cap_unresolve__put
cap_unresolve__fvar:
    movl 12(%r15,%rdi,4), %edx
    movl (%r15,%rdx,4), %edx
    shrl $8, %edx
    andl $6, %edx
    orl %edx, %eax
    orl $1, %eax
    cmpl $8, 8(%r15,%rdi,4)
    jb cap_unresolve__put
    orl $8, %eax
    jmp cap_unresolve__put
cap_unresolve__const:
    movq $0, 24(%r15,%rdi,4)
    movl $8, %esi
    movl 12(%r15,%rdi,4), %edx
    movl (%r15,%rdx,4), %edx
    shrl $8, %edx
    andl $2, %edx
    orl %edx, %eax
    orl $4, %eax
    jmp cap_unresolve__put
cap_unresolve__lit:
    cmpl $8, %ecx
    je cap_unresolve__let
    cmpl $11, %ecx
    je cap_unresolve__proj
    orl $4, %eax
    cmpl $9, %ecx
    jne cap_unresolve__put
    leaq 6(%rdi), %rdx
    cmpq %rdx, 8(%r15,%rdi,4)
    jne cap_unresolve__put
    cmpq %r8, %rdx
    jae cap_unresolve__put
    cmpb $29, (%r15,%rdx,4)
    jne cap_unresolve__put
    orl $8, %eax
    movq 32(%r15,%rdi,4), %rsi
    leaq 10(%rsi,%rsi), %rsi
    jmp cap_unresolve__put
cap_unresolve__proj:
    movl $8, %esi
    movl 12(%r15,%rdi,4), %edx
    movl (%r15,%rdx,4), %eax
    orl $1024, %eax
    movl %eax, %edx
    movl $4096, %r9d
    jmp cap_unresolve__two
cap_unresolve__let:
    movl $8, %esi
    movl 8(%r15,%rdi,4), %ecx
    movl 12(%r15,%rdi,4), %edx
    movl (%r15,%rcx,4), %eax
    movl (%r15,%rdx,4), %edx
    movl %eax, %ecx
    orl %edx, %ecx
    andl $3840, %ecx
    andl $61440, %eax
    andl $61440, %edx
    cmpl %edx, %eax
    cmovbl %edx, %eax
    orl %ecx, %eax
    movl 24(%r15,%rdi,4), %edx
    movl (%r15,%rdx,4), %edx
    movl $8192, %r9d
    jmp cap_unresolve__two
cap_unresolve__bin:
    movl $3, %esi
    movl 4(%r15,%rdi,4), %ecx
    movl 8(%r15,%rdi,4), %edx
    movl (%r15,%rcx,4), %eax
    movl (%r15,%rdx,4), %edx
    movl $4096, %r9d
cap_unresolve__two:
    movl %eax, %ecx
    orl %edx, %ecx
    andl $3840, %ecx
    andl $61440, %eax
    andl $61440, %edx
    cmpl %edx, %eax
    cmovbl %edx, %eax
    addl %r9d, %eax
    movl $61440, %edx
    cmpl %edx, %eax
    cmoval %edx, %eax
    orl %ecx, %eax
    shrl $8, %eax
cap_unresolve__put:
    movb %al, 1(%r15,%rdi,4)
    jmp cap_unresolve__next
cap_unresolve__other:
    movl $6, %esi
    cmpl $21, %ecx
    je cap_unresolve__list
    cmpl $28, %ecx
    je cap_unresolve__str
    movl $0, 16(%r15,%rdi,4)
    cmpl $26, %ecx
    jne cap_unresolve__next
    movl $8, %esi
    jmp cap_unresolve__next
cap_unresolve__list:
    movq 8(%r15,%rdi,4), %rsi
    addq $1, %rsi
    shrq %rsi
    leaq 4(%rsi,%rsi), %rsi
    jmp cap_unresolve__next
cap_unresolve__str:
    movq 8(%r15,%rdi,4), %rsi
    addq $7, %rsi
    shrq $3, %rsi
    leaq 4(%rsi,%rsi), %rsi
    jmp cap_unresolve__next
cap_unresolve__pad:
    movl $1, %esi
cap_unresolve__next:
    addq %rsi, %rdi
cap_unresolve__test:
    cmpq %r8, %rdi
    jb cap_unresolve__node
    retq
.size cap_unresolve, .-cap_unresolve
.globl cap_zero_seen
.type cap_zero_seen, @function
cap_zero_seen:
    addq %rsi, %rdi
    xorl %eax, %eax
    subq %rsi, %rax
cap_zero_seen__loop:
    movq (%rdi,%rax), %rcx
    orq 8(%rdi,%rax), %rcx
    orq 16(%rdi,%rax), %rcx
    orq 24(%rdi,%rax), %rcx
    orq 32(%rdi,%rax), %rcx
    orq 40(%rdi,%rax), %rcx
    orq 48(%rdi,%rax), %rcx
    orq 56(%rdi,%rax), %rcx
    jne cap_zero_seen__fill
    addq $64, %rax
    jne cap_zero_seen__loop
cap_zero_seen__end:
    subq %rsi, %rdi
    movq %rsi, %rax
    retq
cap_zero_seen__fill:
    xorl %ecx, %ecx
cap_zero_seen__line:
    movq %rcx, (%rdi,%rax)
    movq %rcx, 8(%rdi,%rax)
    movq %rcx, 16(%rdi,%rax)
    movq %rcx, 24(%rdi,%rax)
    movq %rcx, 32(%rdi,%rax)
    movq %rcx, 40(%rdi,%rax)
    movq %rcx, 48(%rdi,%rax)
    movq %rcx, 56(%rdi,%rax)
    addq $64, %rax
    testl $4095, %eax
    jne cap_zero_seen__line
    testq %rax, %rax
    jne cap_zero_seen__loop
    jmp cap_zero_seen__end
.size cap_zero_seen, .-cap_zero_seen
.globl cap_tiers_2
.type cap_tiers_2, @function
cap_tiers_2:
    cmpq $0, 2184(%r14)
    je cap_tiers_2__ret
    movq 72(%r14), %rax
    leaq 268435456(%rax), %rcx
    movq 2192(%r14), %rdx
    cmpq %rdx, %rcx
    ja cl_exhausted
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, %r9
    shrq $2, %r9
    subq %r9, %r8
    movl $4194304, %r9d
    cmpq %r9, %r8
    cmovaq %r9, %r8
    addq %rcx, %r8
    movq %rax, 2104(%r14)
    movl $0, (%r15,%rax,4)
    movl $0, 4(%r15,%rax,4)
    movq %rcx, 2048(%r14)
    movq %rcx, 2112(%r14)
    movq %r8, 2056(%r14)
    movq %rcx, 72(%r14)
    movq %rdx, 80(%r14)
    movq %rdx, 88(%r14)
    subq $3, 88(%r14)
cap_tiers_2__ret:
    retq
.size cap_tiers_2, .-cap_tiers_2
