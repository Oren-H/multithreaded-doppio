# @function const_val_at const_inst_at
.text
.globl const_val_at
.type const_val_at, @function
const_val_at:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    callq kr_ctval_get
    testl %eax, %eax
    jne const_val_at__done
    movl 8(%r15,%rbx,4), %edi
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    cmpb $2, 0(%rax)
    jne cl_exhausted
    movl %edi, %r11d
    movl 12(%rax), %ecx
    leaq (%rdx,%rcx,8), %rdi
    movl (%rdi), %r8d
    addq $4, %rdi
    movl 12(%r15,%rbx,4), %esi
    movq 8(%r15,%rsi,4), %rdx
    leaq 16(%r15,%rsi,4), %rsi
    cmpq %r8, %rdx
    jbe const_val_at__n
    movq %r8, %rdx
const_val_at__n:
    movl 20(%rax), %ecx
    callq inst_lparams_x
    movl %eax, %ebp
    movl %ebx, %edi
    movl %eax, %esi
    callq kr_ctval_put
    movl %ebp, %eax
const_val_at__done:
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size const_val_at, .-const_val_at
.globl const_inst_at
.type const_inst_at, @function
const_inst_at:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movl %edi, %ebx
    movl %esi, %ebp
    movl 8(%r15,%rbx,4), %edi
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    movl %edi, %r11d
    movl 12(%rax), %ecx
    leaq (%rdx,%rcx,8), %rdi
    movl (%rdi), %r8d
    addq $4, %rdi
    movl 12(%r15,%rbx,4), %esi
    movq 8(%r15,%rsi,4), %rdx
    leaq 16(%r15,%rsi,4), %rsi
    cmpq %r8, %rdx
    jbe const_inst_at__n
    movq %r8, %rdx
const_inst_at__n:
    movl %ebp, %ecx
    callq inst_lparams_x
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq
.size const_inst_at, .-const_inst_at
