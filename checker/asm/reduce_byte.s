# @function reduce_byte
.text
.globl reduce_byte
.type reduce_byte, @function
reduce_byte:
    cmpq 56(%r14), %rsp
    jb cl_exhausted
    pushq %rbx
    pushq %rbp
    pushq %r12
    movq %rsi, %r12
    movl 4(%r15,%rdi,4), %eax
    movl 8(%r15,%rdi,4), %ebp
    cmpb $4, 0(%r15,%rax,4)
    je reduce_byte__one
    movl 4(%r15,%rax,4), %ecx
    movl 8(%r15,%rax,4), %edi
    movl 8(%r15,%rcx,4), %edx
    cmpl 8600(%r14), %edx
    jne reduce_byte__none
    movq %r12, %rsi
    callq whnf
    cmpb $10, 0(%r15,%rax,4)
    jne reduce_byte__none
    cmpl $0, 12(%r15,%rax,4)
    je reduce_byte__none
    movl 8(%r15,%rax,4), %ebx
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    xorl %ebp, %ebp
    cmpb $9, 0(%r15,%rax,4)
    je reduce_byte__lit
    cmpl 8472(%r14), %eax
    jne reduce_byte__none
    jmp reduce_byte__get
reduce_byte__lit:
    movq $-1, %rbp
    testl $2048, 0(%r15,%rax,4)
    jne reduce_byte__get
    movq 8(%r15,%rax,4), %rbp
reduce_byte__get:
    movl $4, %edi
    callq lit_ok
    testl %eax, %eax
    je reduce_byte__none
    xorl %edi, %edi
    cmpq 8(%r15,%rbx,4), %rbp
    jae reduce_byte__mk
    leaq 16(%r15,%rbx,4), %rcx
    movzbl (%rcx,%rbp), %edi
reduce_byte__mk:
    callq st_mk_natlit
    jmp reduce_byte__ret
reduce_byte__one:
    movl 8(%r15,%rax,4), %edx
    cmpl 8596(%r14), %edx
    jne reduce_byte__none
    movl %ebp, %edi
    movq %r12, %rsi
    callq whnf
    cmpb $10, 0(%r15,%rax,4)
    jne reduce_byte__none
    cmpl $0, 12(%r15,%rax,4)
    je reduce_byte__none
    movl 8(%r15,%rax,4), %ebx
    movl $4, %edi
    callq lit_ok
    testl %eax, %eax
    je reduce_byte__none
    movq 8(%r15,%rbx,4), %rdi
    callq st_mk_natlit
    jmp reduce_byte__ret
reduce_byte__none:
    xorl %eax, %eax
reduce_byte__ret:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size reduce_byte, .-reduce_byte
