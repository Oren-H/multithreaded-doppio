# @function lvl_simplify lvl_combining

.text
.globl lvl_simplify
.type lvl_simplify, @function
lvl_simplify:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    movl 16(%r15,%rdi,4), %eax
    testl %eax, %eax
    jne lvl_simplify__hit
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $8, %rsp
    movl %edi, %ebx
    xorl %r12d, %r12d
lvl_simplify__peel:
    cmpb $17, 0(%r15,%rdi,4)
    jne lvl_simplify__base
    movl 8(%r15,%rdi,4), %edi
    addq $1, %r12
    jmp lvl_simplify__peel
lvl_simplify__base:
    movl %edi, %r13d
    movzbl 0(%r15,%rdi,4), %ecx
    cmpl $18, %ecx
    je lvl_simplify__bin
    cmpl $19, %ecx
    je lvl_simplify__bin
    cmpl $16, %ecx
    je lvl_simplify__leaf
    cmpl $20, %ecx
    jne cl_exhausted
lvl_simplify__leaf:
    movl %edi, %eax
    jmp lvl_simplify__wrapq
lvl_simplify__bin:
    movl 8(%r15,%r13,4), %edi
    callq lvl_simplify
    movl %eax, %ebp
    movl 12(%r15,%r13,4), %edi
    callq lvl_simplify
    movl %eax, %esi
    cmpb $18, 0(%r15,%r13,4)
    jne lvl_simplify__imax
    movl %ebp, %edi
    callq lvl_combining
    jmp lvl_simplify__wrapq
lvl_simplify__imax:
    cmpb $16, 0(%r15,%rbp,4)
    je lvl_simplify__sb
    cmpb $17, 0(%r15,%rbp,4)
    jne lvl_simplify__imax2
    movl 8(%r15,%rbp,4), %eax
    cmpb $16, 0(%r15,%rax,4)
    je lvl_simplify__sb
lvl_simplify__imax2:
    cmpb $16, 0(%r15,%rsi,4)
    je lvl_simplify__sb
    cmpb $17, 0(%r15,%rsi,4)
    jne lvl_simplify__mkimax
    movl %ebp, %edi
    callq lvl_combining
    jmp lvl_simplify__wrapq
lvl_simplify__mkimax:
    cmpl 8(%r15,%r13,4), %ebp
    jne lvl_simplify__mk2
    cmpl 12(%r15,%r13,4), %esi
    jne lvl_simplify__mk2
    movl %r13d, %eax
    jmp lvl_simplify__wrapq
lvl_simplify__mk2:
    movl %ebp, %edi
    callq st_mk_limax
    jmp lvl_simplify__wrapq
lvl_simplify__sb:
    movl %esi, %eax
lvl_simplify__wrapq:
    testq %r12, %r12
    je lvl_simplify__put
    cmpl %r13d, %eax
    jne lvl_simplify__wrap
    movl %ebx, %eax
    jmp lvl_simplify__put
lvl_simplify__wrap:
    movl %eax, %edi
    callq st_mk_lsucc
    subq $1, %r12
    jne lvl_simplify__wrap
lvl_simplify__put:
    movl %eax, 16(%r15,%rbx,4)
    addq $8, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
lvl_simplify__hit:
    retq
.size lvl_simplify, .-lvl_simplify
.globl lvl_combining
.type lvl_combining, @function
lvl_combining:
    pushq %rbx
    xorl %ebx, %ebx
lvl_combining__loop:
    cmpb $16, 0(%r15,%rdi,4)
    jne lvl_combining__n1
    movl %esi, %eax
    jmp lvl_combining__wrap
lvl_combining__n1:
    cmpb $16, 0(%r15,%rsi,4)
    jne lvl_combining__n2
    movl %edi, %eax
    jmp lvl_combining__wrap
lvl_combining__n2:
    cmpb $17, 0(%r15,%rdi,4)
    jne lvl_combining__mk
    cmpb $17, 0(%r15,%rsi,4)
    jne lvl_combining__mk
    movl 8(%r15,%rdi,4), %edi
    movl 8(%r15,%rsi,4), %esi
    addq $1, %rbx
    jmp lvl_combining__loop
lvl_combining__mk:
    callq st_mk_lmax
lvl_combining__wrap:
    testq %rbx, %rbx
    je lvl_combining__out
    movl %eax, %edi
    callq st_mk_lsucc
    subq $1, %rbx
    jmp lvl_combining__wrap
lvl_combining__out:
    popq %rbx
    retq
.size lvl_combining, .-lvl_combining
