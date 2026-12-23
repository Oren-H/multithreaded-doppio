# @function reduce_nat reduce_nat2
.text
.globl reduce_nat
.type reduce_nat, @function
reduce_nat:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    cmpb $5, (%r15,%rdi,4)
    jne reduce_nat__none0
    movl 4(%r15,%rdi,4), %eax
    cmpb $5, (%r15,%rax,4)
    jne reduce_nat__full
    movl 4(%r15,%rax,4), %ecx
    cmpb $4, (%r15,%rcx,4)
    jne reduce_nat__none0
reduce_nat__full:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsi, %r12
    movl 4(%r15,%rdi,4), %eax
    movl 8(%r15,%rdi,4), %ebp
    movzbl (%r15,%rax,4), %ecx
    cmpl $4, %ecx
    je reduce_nat__one
    cmpl $5, %ecx
    jne reduce_nat__none
    movl 4(%r15,%rax,4), %ecx
    movl 8(%r15,%rax,4), %ebx
    cmpb $4, (%r15,%rcx,4)
    jne reduce_nat__none
reduce_nat__two:
    movl 12(%r15,%rcx,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne reduce_nat__none
    movl 8(%r15,%rcx,4), %edx
    movzbl 20(%r15,%rdx,4), %eax
    andl $31, %eax
    subl $8, %eax
    jbe reduce_nat__none
    cmpl $14, %eax
    ja reduce_nat__byte
    subl $1, %eax
    movl %ebx, %edi
    movl %eax, %ebx
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,4)
    je reduce_nat__a_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit
reduce_nat__a_lit:
    shlq $32, %rax
    orq %rax, %rbx
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,4)
    je reduce_nat__b_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit
reduce_nat__b_lit:
    movl %eax, %edx
    movq %rbx, %rsi
    shrq $32, %rsi
    movl %ebx, %edi
    callq nat_binop
    jmp reduce_nat__ret
reduce_nat__one:
    movl 12(%r15,%rax,4), %edx
    cmpq $0, 8(%r15,%rdx,4)
    jne reduce_nat__none
    movl 8(%r15,%rax,4), %edx
    cmpl 8212(%r14), %edx
    jne reduce_nat__byte
    movl $1, %edi
    callq lit_ok
    testl %eax, %eax
    je reduce_nat__none
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $9, (%r15,%rax,4)
    je reduce_nat__s_lit
    cmpl 8472(%r14), %eax
    jne reduce_nat__none
    xorl %edi, %edi
    callq st_mk_natlit
reduce_nat__s_lit:
    movl %eax, %edi
    callq nat_succ
    jmp reduce_nat__ret
reduce_nat__none:
    xorl %eax, %eax
reduce_nat__ret:
    popq %r12
    popq %rbp
    popq %rbx
    retq
reduce_nat__none0:
    xorl %eax, %eax
    retq
reduce_nat__byte:
    movq %r12, %rsi
    popq %r12
    popq %rbp
    popq %rbx
    jmp reduce_byte
.size reduce_nat, .-reduce_nat
.globl reduce_nat2
.type reduce_nat2, @function
reduce_nat2:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rcx, %r12
    movl %esi, %ebx
    movl %edx, %ebp
    movl %edi, %ecx
    jmp reduce_nat__two
.size reduce_nat2, .-reduce_nat2
