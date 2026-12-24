# @function lvl_flat
.text
.globl lvl_flat
.type lvl_flat, @function
lvl_flat:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $5192, %rsp
    movl %esi, %r13d
    xorl %r8d, %r8d
    movq $0, 264(%rsp)
    movq $0, 272(%rsp)
    movq $0, 280(%rsp)
    movq $0, 288(%rsp)
    movq $0, 296(%rsp)
    movq $0, 304(%rsp)
    movq $0, 312(%rsp)
    movq $0, 320(%rsp)
    movq $0, 328(%rsp)
    movq $0, 336(%rsp)
    movq $0, 344(%rsp)
    movq $0, 352(%rsp)
    movq $0, 360(%rsp)
    movq $0, 368(%rsp)
    movq $0, 376(%rsp)
    movq $0, 384(%rsp)
    movabsq $11400714819323198485, %r10
    leaq 392(%rsp), %r12
    leaq 264(%rsp), %r11
lvl_flat__side:
    xorl %ebx, %ebx
    xorl %esi, %esi
    movl $600, %ebp
    movq %r12, %r9
lvl_flat__node:
    movzbl 0(%r15,%rdi,4), %eax
    cmpl $18, %eax
    je lvl_flat__max
    cmpl $20, %eax
    je lvl_flat__param
    cmpl $17, %eax
    je lvl_flat__succ
    cmpl $16, %eax
    jne lvl_flat__none
    cmpl %ebx, %esi
    cmoval %esi, %ebx
lvl_flat__pop:
    cmpq %r12, %r9
    je lvl_flat__done
    subq $8, %r9
    movl (%r9), %edi
    movl 4(%r9), %esi
    jmp lvl_flat__node
lvl_flat__max:
    subl $1, %ebp
    jb lvl_flat__none
    movl 12(%r15,%rdi,4), %eax
    movl %eax, (%r9)
    movl %esi, 4(%r9)
    addq $8, %r9
    movl 8(%r15,%rdi,4), %edi
    jmp lvl_flat__node
lvl_flat__succ:
    subl $1, %ebp
    jb lvl_flat__none
    addl $1, %esi
    movl 8(%r15,%rdi,4), %edi
    jmp lvl_flat__node
lvl_flat__param:
    cmpl %ebx, %esi
    cmoval %esi, %ebx
    cmpl $7, %esi
    ja lvl_flat__none
    movq %rdi, %rcx
    imulq %r10, %rcx
    shrq $58, %rcx
lvl_flat__probe:
    movl $1, %edx
    shlq %cl, %rdx
    testq %rdx, %r8
    je lvl_flat__new
    cmpl %edi, 8(%rsp,%rcx,4)
    je lvl_flat__have
    addl $1, %ecx
    andl $63, %ecx
    jmp lvl_flat__probe
lvl_flat__new:
    orq %rdx, %r8
    cmpq $-1, %r8
    je lvl_flat__none
    movl %edi, 8(%rsp,%rcx,4)
lvl_flat__have:
    orq %rdx, (%r11,%rsi,8)
    jmp lvl_flat__pop
lvl_flat__done:
    leaq 328(%rsp), %rax
    cmpq %rax, %r11
    je lvl_flat__both
    movl %ebx, (%rsp)
    movq %rax, %r11
    movl %r13d, %edi
    jmp lvl_flat__side
lvl_flat__both:
    movl (%rsp), %ecx
    movl %ebx, %esi
    cmpl %esi, %ecx
    cmoval %ecx, %esi
    movl $7, %eax
    cmpl %eax, %esi
    cmoval %eax, %esi
    xorl %r9d, %r9d
    xorl %r10d, %r10d
    xorl %r11d, %r11d
    xorl %r12d, %r12d
lvl_flat__k:
    orq 264(%rsp,%rsi,8), %r9
    orq 328(%rsp,%rsi,8), %r10
    movq %r9, %rax
    orq %r10, %rax
    movq %rax, %rdx
    xorq %r10, %rax
    orq %rax, %r11
    xorq %r9, %rdx
    orq %rdx, %r12
    subl $1, %esi
    jae lvl_flat__k
    movl $4, %eax
    testq %r11, %r11
    jne lvl_flat__b1
    cmpl %ebx, %ecx
    ja lvl_flat__b1
    movl $5, %eax
lvl_flat__b1:
    testq %r12, %r12
    jne lvl_flat__out
    cmpl %ecx, %ebx
    ja lvl_flat__out
    orl $2, %eax
lvl_flat__out:
    addq $5192, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq
lvl_flat__none:
    xorl %eax, %eax
    jmp lvl_flat__out
.size lvl_flat, .-lvl_flat
