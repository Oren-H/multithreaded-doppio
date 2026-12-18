# @function ib_class_former_ty

.text
.globl ib_class_former_ty
.type ib_class_former_ty, @function
ib_class_former_ty:
    pushq %rbx
    pushq %rbp
    pushq %r12
    movl 16(%rsi), %eax
    cmpl $4294967295, %eax
    je ib_class_former_ty__out
    cmpl 0(%rdi), %eax
    jae ib_class_former_ty__bv
    movq 48(%rdi), %rcx
    imulq $40, %rax, %rax
    movl 4(%rcx,%rax), %eax
    jmp ib_class_former_ty__ret
ib_class_former_ty__bv:
    xorl %edi, %edi
    callq st_mk_bvar
    jmp ib_class_former_ty__ret
ib_class_former_ty__out:
    movl 4(%rsi), %r12d
    movl 0(%rsi), %edi
    callq env_find
    testq %rax, %rax
    je cl_exhausted
    cmpb $4, 0(%rax)
    jne cl_exhausted
    movq %rax, %rbx
    movq %rdx, %rbp
    movq %rbx, %rdi
    movq %rbp, %rsi
    callq ib_family_telescope
    movq %rax, %rcx
    movl 12(%rbx), %eax
    leaq 0(%rbp,%rax,8), %rdi
    movl 0(%rdi), %edx
    addq $4, %rdi
    movl %r12d, %eax
    leaq 16(%r15,%rax,4), %rsi
    movl 8(%r15,%rax,4), %eax
    cmpq %rax, %rdx
    jbe ib_class_former_ty__n
    movq %rax, %rdx
ib_class_former_ty__n:
    callq inst_lparams
ib_class_former_ty__ret:
    popq %r12
    popq %rbp
    popq %rbx
    retq
.size ib_class_former_ty, .-ib_class_former_ty
